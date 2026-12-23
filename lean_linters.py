#!/usr/bin/env python3
"""Linter-based checks for `[elaboration]` conventions, on ONE Lean file.

The convention study marked these programs `[elaboration]`: they need facts that exist only while
Lean checks the code. For one file, Lean's own linters provide many of them. Two sources:

  1. Compile the file with these linters on (`lake env lean -D...`):
       linter.unusedVariables (+ analyzeTactics: also variables inside tactic proofs; off by default)
       linter.style.multiGoal (Mathlib)
       linter.unusedSectionVars (on by default)
     plus Lean's deprecation warnings.
  2. Batteries' `#lint` on the file's declarations: unusedArguments, unusedHavesSuffices, simpNF.

No warning counts as "pass" only if Lean finished: the compile exits 0, and `#lint` prints its
closing line `-- Found N errors in M declarations` with N equal to the problems read from its
output (lint_problem). Otherwise, or on a timeout or crash, every slot is "not run" with the
reason.

Each warning is mapped to the conventions whose program sentence names it
(conventions_sorted.json, A_program / B_program). Unused variables are split into:
  - a declaration's own binders (before the statement's colon): "hypothesis in neither the
    statement nor the proof" conventions;
  - names inside a proof (`have`, `fun`, pattern variables): "unused local have/let" conventions;
    those a `have`/`suffices` introduces are also kept apart ("local-have", C63).

Usage (inside WSL): python lean_linters.py <repo> <file> [--out out.json]
"""
import argparse
import json
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from export_decls import module_name                     # noqa: E402
from trial_edits import RX_DECL, header_end, mask_code   # noqa: E402  (same header parsing)

# the text just before a name that a `have`/`suffices` introduces (Lean reports the name's position)
RX_HAVE_NAME = re.compile(r"(?<![\w'.])(?:have|suffices)[ \t]+$")

# convention -> (side, which warnings count), from each convention's program sentence
MAP = {
    # "every theorem hypothesis / typeclass binder that appears in neither the statement nor the proof"
    "C8": ("B", ["binder"]), "C458": ("B", ["binder"]), "C499": ("B", ["binder"]),
    "C622": ("B", ["binder"]), "C694": ("B", ["binder"]),
    # "every typeclass binder that does not appear in the statement and is not used in the proof"
    "C558": ("B", ["binder-inst"]),
    "C751": ("B", ["binder"]), "C511": ("B", ["binder"]),
    # "every unused variable, hypothesis, local have/let" (binders and proof-local names)
    "C214": ("B", ["binder", "local"]), "C252": ("B", ["binder", "local"]),
    "C627": ("B", ["binder", "local"]),
    # "every location reported by the unusedHavesSuffices and unused-variables linters"; of the
    # proof-local names only those a `have`/`suffices` introduces ("local-have"): an unused name
    # in a pattern (`⟨x, hx⟩`) or an `∃ (h : p)` binder is not an unused hypothesis or an
    # unnecessary intermediate fact
    "C63": ("B", ["binder", "local-have", "unusedHavesSuffices"]),
    # multiGoal linter (A and B use the same program)
    "C39": ("AB", ["multiGoal"]),
    # unused `variable` declarations
    "C456": ("B", ["unusedSectionVars"]), "C515": ("B", ["unusedSectionVars"]),
    # uses of deprecated declarations
    "C675": ("B", ["deprecated"]),
    # "every @[simp] lemma provable by simp from the other simp lemmas": only the simpNF reports
    # that say other simp lemmas rewrite or prove it (lhs_simplifies)
    "C152": ("B", ["simpNF-lhs"]),
    # simpNF (every report but a loop; "simpNF-lhs" is a part of "simpNF", see lhs_simplifies)
    "C157": ("AB", ["simpNF", "simpNF-lhs"]),
    "C310": ("B", ["simpNF", "simpNF-lhs"]), "C542": ("B", ["simpNF", "simpNF-lhs"]),
    "C643": ("B", ["simpNF-loop"]),
    # "every @[simp] lemma whose left-hand side is simplified by existing simp lemmas": the simpNF
    # reports that say so (lhs_simplifies); added to the study's `nolint simpNF` program
    # (program_checks.py LINT_ADDS)
    "C107": ("full", ["simpNF-lhs"]),
    # "run the linters and flag every warning"
    "C287": ("A", ["any"]),
    # "every @[simp] lemma whose left-hand side head is a variable": Lean's own warning
    # (warning.simp.varHead); added to the study's program, which can never fire
    "C150": ("B", ["simpVarHead"]),
}

class SkipStep(Exception):
    """--skip: Lean is not run."""


RX_WARN = re.compile(r"^(?P<file>[^\n:]+):(?P<line>\d+):(?P<col>\d+): warning: (?P<msg>.*?)(?=^\S[^\n]*:\d+:\d+: |\Z)",
                     re.M | re.S)


def classify(msg):
    if "warning.simp.varHead" in msg or "has a variable as head symbol" in msg:
        return "simpVarHead"
    if "linter.style.multiGoal" in msg or "goals and ends with" in msg:
        return "multiGoal"
    if "linter.unusedSectionVars" in msg or "automatically included section variable" in msg:
        return "unusedSectionVars"
    if "deprecated" in msg:
        return "deprecated"
    if "linter.unusedVariables" in msg or "is not explicitly referenced" in msg or "unused variable" in msg:
        return "unusedVariables"
    return "other"


RX_SIMP_ONLY = re.compile(r"\b(?:simp|dsimp)(?: \+contextual)? only \[([^\]]*)\]")


def lhs_simplifies(msg):
    """Does this simpNF report say the lemma's left-hand side is simplified by existing simp
    lemmas (C107)? Batteries' simpNF (Batteries/Tactic/Lint/Simp.lean:128-223, Batteries 31a4910
    as pinned by this Mathlib) simplifies the left-hand side `lhs` to `lhs'` with every simp lemma
    but the lemma itself (a report where the lemma rewrites its own left-hand side is dropped,
    :168-170), then reports:
      - "Left-hand side simplifies from ... using simp only [...]" (:183-189): lhs' is not lhs;
      - "simp can prove this: by simp only [...]" (:176-182): only when simplifying the left-hand
        side gave a proof (`prf1.isNone` reports nothing, :177), i.e. it was rewritten; for a
        `rfl` lemma there is never a proof (dsimp, :161-163), so never this report;
      - "Left-hand side does not simplify, when using the simp lemma on itself" (:190-221): the
        left-hand side is in simp-normal form; not C107.
    The lemmas are listed as `simp only [*, a, b]`, `*` standing for the lemma's own hypotheses
    (:119, :150-151): a report whose list names no lemma (only `*`) simplified the left-hand side
    with the lemma's own hypotheses, not with existing simp lemmas, so it is not counted."""
    if not (msg.startswith("Left-hand side simplifies from") or
            re.match(r"d?simp can prove this", msg)):
        return False
    m = RX_SIMP_ONLY.search(msg)
    used = [x.strip() for x in m.group(1).split(",")] if m else []
    return any(x and x != "*" for x in used)


def binder_spans(text):
    """(start offset, end offset) of each declaration's binder region (keyword .. statement colon)."""
    code, _ = mask_code(text)
    return [(m.start(), header_end(code, m.end())) for m in RX_DECL.finditer(code)]


def in_inst_binder(text, spans, off):
    """Is offset `off` inside a typeclass binder `[...]` of a declaration's binder region?"""
    for a, e in spans:
        if a <= off < e:
            stack = []
            for ch in text[a:off]:
                if ch in "([{⦃⟨":
                    stack.append(ch)
                elif ch in ")]}⦄⟩" and stack:
                    stack.pop()
            return bool(stack) and stack[-1] == "["
    return False


def inst_argument(msg):
    """Does a #lint unusedArguments report name a typeclass binder? Batteries writes each unused
    argument with its brackets, `argument 5: [DecidableEq J]` or `argument 3: [h : Ring R]` for a
    typeclass binder, `argument 2: (h : n = 1)` or `{x : α}` for the others (Batteries
    Tactic/Lint/Misc.lean, unusedArguments)."""
    return re.search(r"argument \d+: \[", msg) is not None


def compile_warnings(repo, rel, timeout):
    args = ["-Dweak.linter.unusedVariables.analyzeTactics=true",
            "-Dweak.linter.style.multiGoal=true", "-Dweak.linter.unusedSectionVars=true"]
    r = subprocess.run(["lake", "env", "lean", *args, rel], cwd=repo, capture_output=True, text=True,
                       timeout=timeout)
    out = r.stdout + r.stderr
    return [(int(m["line"]), int(m["col"]), m["msg"].strip()) for m in RX_WARN.finditer(out)
            if m["file"].endswith(rel)], r.returncode


def batteries_lint(repo, module, timeout):
    """`#lint only unusedArguments unusedHavesSuffices simpNF in <module>` -> [(linter, decl, msg)]."""
    with tempfile.TemporaryDirectory(prefix="lint-") as tmp:
        f = pathlib.Path(tmp) / "LintOne.lean"
        f.write_text(f"import {module}\nimport Batteries.Tactic.Lint\n\n"
                     f"#lint only unusedArguments unusedHavesSuffices simpNF in {module}\n")
        r = subprocess.run(["lake", "env", "lean", str(f)], cwd=repo, capture_output=True, text=True,
                           timeout=timeout)
    out = r.stdout + r.stderr
    return parse_lint(out), out


RX_LINT_HEAD = re.compile(r"/- The `(\w+)` linter reports:")
RX_LINT_ITEM = re.compile(r"#check @?(\S+)\s*/-\s*(.*?)\s*-/", re.S)
# `#lint`'s closing line, printed whether or not it finds anything (Batteries at this Mathlib,
# Batteries/Tactic/Lint/Frontend.lean:243-247 and 312-315)
RX_LINT_DONE = re.compile(r"-- Found (\d+) errors? in \d+ declarations")


def lint_problem(out, found):
    """Why `#lint`'s output cannot be trusted, or None. The closing line must be there, and the number of problems it gives must equal the
    entries parse_lint read from the output."""
    m = RX_LINT_DONE.search(out)
    if not m:
        return "#lint printed no closing line ('-- Found N errors in M declarations')"
    if int(m.group(1)) != len(found):
        return f"#lint says it found {m.group(1)} problems, but {len(found)} were read"
    return None


def parse_lint(out):
    """Batteries `#lint` output -> [(linter, decl, msg)]. Format (Batteries at this Mathlib):
         /- The `simpNF` linter reports:
         ...explanation... -/
         -- <module>
         #check @foo /- simp can prove this:
           by simp only [...]
         ... -/
    Each `#check` entry belongs to the last linter header above it; messages may span lines."""
    heads = [(m.start(), m.group(1)) for m in RX_LINT_HEAD.finditer(out)]
    found = []
    for m in RX_LINT_ITEM.finditer(out):
        linter = None
        for pos, name in heads:
            if pos < m.start():
                linter = name
        if linter:
            found.append((linter, m.group(1), " ".join(m.group(2).split())))
    return found


RX_DECL_NAME = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial|public|"
    r"meta)\s+)*(?:theorem|lemma|def|abbrev|instance|opaque|axiom|structure|class(?:\s+inductive)?|"
    r"inductive|alias)\s+(⟨[^⟩]*⟩|[\w.'«»!?₀-₉]+)")
RX_SCOPE = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:public|noncomputable|meta)\s+)*"
                      r"(namespace|section|mutual|end)\b[ \t]*([\w.'«»]*)")


def decl_lines(repo, rel):
    """Where the file declares each name: (full name -> line, last part -> [lines]). Names are
    read from the text (`theorem foo`, `@[simp] alias bar := …`, `alias ⟨a, b⟩ := …`,
    `class Foo`, ...), with the enclosing `namespace`s put in front (`_root_.` taken off). The
    line is where the declaration's text starts (an `@[...]` above it included, as before
    revised; its docstring not). The fields of a `structure`/`class` written in the file are
    names too (`Foo.bar` at the field's line). `short` keeps each full name with its line."""
    text = (pathlib.Path(repo) / rel).read_text()
    code, _ = mask_code(text)
    events = sorted([(m.start(), "scope", m) for m in RX_SCOPE.finditer(code)]
                    + [(m.start(), "decl", m) for m in RX_DECL_NAME.finditer(code)],
                    key=lambda e: e[0])
    stack, full, short = [], {}, {}       # stack: (kind, namespace parts it added)
    for pos, kind, m in events:
        if kind == "scope":
            word, name = m.group(1), m.group(2)
            parts = name.split(".") if name else []
            if word == "end":
                if stack:
                    stack.pop()
            else:
                stack.append(parts if word == "namespace" else [])
            continue
        line = code.count("\n", 0, pos) + 1
        written = m.group(1)
        names = [n.strip() for n in written.strip("⟨⟩").split(",")] if written.startswith("⟨") \
            else [written]
        ns = [p for parts in stack for p in parts]
        for n in names:
            n = n.replace("«", "").replace("»", "").rstrip(".")
            fn = n[len("_root_."):] if n.startswith("_root_.") else ".".join(ns + [n])
            full.setdefault(fn, line)
            short.setdefault(fn.split(".")[-1], []).append((fn, line))
            if re.search(r"\b(?:structure|class)\s+$", code[m.start():m.start(1)]):
                for fld, fline in field_lines(code, line):
                    full.setdefault(f"{fn}.{fld}", fline)
                    short.setdefault(fld, []).append((f"{fn}.{fld}", fline))
    return full, short


RX_FIELD = re.compile(r"([ \t]+)(?:(?:protected|private)[ \t]+)?([^\W\d][\w'₀-₉!?]*)[ \t]*"
                      r"(?=[:({\[⦃]|$)")


def field_lines(code, line):
    """The fields a structure or class declared at `line` writes: [(name, line)]. Its block is
    the lines below it up to the next line that starts at column 0; a field is a line indented
    as little as any line of the block, starting with its name (`bar : …`, `bar {x} : …`,
    `protected bar …`). Deeper lines (a field's type written over several lines) are not."""
    rows = code.split("\n")
    block = []
    for i in range(line, len(rows)):          # 0-based index of the line below `line`
        if rows[i][:1].strip():
            break
        if rows[i].strip():
            block.append(i)
    if not block:
        return []
    ind = min(len(rows[i]) - len(rows[i].lstrip()) for i in block)
    out = []
    for i in block:
        m = RX_FIELD.match(rows[i])
        if m and len(m.group(1)) == ind and m.group(2) not in ("where", "extends", "mk", "deriving"):
            out.append((m.group(2), i + 1))
    return out


def lint_line(where, decl):
    """The line of `#lint`'s declaration `decl` in the file, or 0 (the whole file). Its full
    name first; else the one declaration of the file with the same last part whose namespace is
    the same once `Add`/`Mul` (any case) are taken out (`AddSubsemigroup.copy`, made by
    `to_additive` from `Subsemigroup.copy`, lands on `Subsemigroup.copy`'s line); else 0 (none,
    or more than one: a name made by `@[simps]` or `@[mk_iff]`, say)."""
    full, short = where
    d = re.sub(r"^_private\.[\w.']*\.0\.", "", decl)     # a private name as Lean prints it
    if d in full:
        return full[d]

    def ns(name):
        return re.sub(r"[Aa]dd|[Mm]ul", "", name.rpartition(".")[0])
    lines = {ln for fn, ln in short.get(d.split(".")[-1], []) if ns(fn) == ns(d)}
    return lines.pop() if len(lines) == 1 else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("repo")
    ap.add_argument("file")
    ap.add_argument("--out", default="")
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--module", default="", help="module name for #lint (default: from the file path)")
    ap.add_argument("--skip", default="", metavar="REASON",
                    help="do not run Lean; every slot is 'not run' with this reason (review_file.py, "
                         "when `lake build` failed)")
    a = ap.parse_args()
    repo = pathlib.Path(a.repo).resolve()
    rel = a.file
    module = a.module or module_name(rel)
    text = (repo / rel).read_text()
    spans = binder_spans(text)
    line_starts = [0] + [m.end() for m in re.finditer("\n", text)]   # offset of each line's start

    # No warning means "pass" only if Lean got to the end: the compile succeeded and #lint printed
    # its closing line with the number of problems we read. Otherwise every slot is "not run",
    # never "pass".
    events, rc, problem = [], None, a.skip or None    # events: (kind, line, col, message)
    try:
        if problem:
            raise SkipStep
        warns, rc = compile_warnings(repo, rel, a.timeout)
        if rc != 0:
            problem = f"the file did not compile with the linters on (exit code {rc})"
        for line, col, msg in warns:
            k = classify(msg)
            if k == "unusedVariables":
                off = line_starts[line - 1] + col
                k = "binder" if any(s <= off < e for s, e in spans) else "local"
                if k == "binder" and in_inst_binder(text, spans, off):
                    events.append(("binder-inst", line, col, msg.splitlines()[0][:200]))
                if k == "local" and RX_HAVE_NAME.search(text[line_starts[line - 1]:off]):
                    events.append(("local-have", line, col, msg.splitlines()[0][:200]))
            events.append((k, line, col, msg.splitlines()[0][:200]))
        lint, lint_out = batteries_lint(repo, module, a.timeout)
        problem = problem or lint_problem(lint_out, lint)
        where = decl_lines(repo, rel)
        for linter, decl, msg in lint:
            line = lint_line(where, decl)
            k = linter
            if linter == "simpNF" and re.search(r"loop|maximum recursion|max.*steps", msg, re.I):
                k = "simpNF-loop"
            elif linter == "simpNF" and lhs_simplifies(msg):
                k = "simpNF-lhs"
            if linter == "unusedArguments":
                k = "binder"
                if inst_argument(msg):
                    events.append(("binder-inst", line, 0, f"#lint {linter}: {decl}: {msg}"[:200]))
            events.append((k, line, 0, f"#lint {linter}: {decl}: {msg}"[:200]))
    except SkipStep:
        pass
    except subprocess.TimeoutExpired:
        problem = f"Lean ran past the {a.timeout} s limit"
    except Exception as e:                  # anything else: say what, do not stop the review
        problem = f"crashed: {type(e).__name__}: {e}"[:300]

    out = {"file": rel, "compiled_ok": rc == 0, "finished": problem is None,
           "problem": problem or "",
           "events": [{"kind": k, "line": l, "col": c, "message": m} for k, l, c, m in events],
           "conventions": {}}
    for cid, (sides, kinds) in MAP.items():
        hits = [e for e in out["events"] if "any" in kinds or e["kind"] in kinds]
        pts = sorted({(e["line"], e["col"]) for e in hits})
        for side in (["A", "B"] if sides == "AB" else [sides]):
            out["conventions"].setdefault(cid, {})[side] = {
                "status": "not run", "method": "Lean linter", "flagged": [],
                "reason": f"Lean linter step failed: {problem}"} if problem else {
                "status": "flags" if pts else "pass", "method": "Lean linter",
                "flagged": [{"line": l, "col": c} for l, c in pts],
                "approx": "via Lean/Mathlib/Batteries linters: " + ", ".join(kinds)}
    js = json.dumps(out, indent=2, ensure_ascii=False)
    if a.out:
        pathlib.Path(a.out).write_text(js)
    else:
        print(js)


if __name__ == "__main__":
    main()
