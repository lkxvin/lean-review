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
  - names inside a proof (`have`, `fun`, pattern variables): "unused local have/let" conventions.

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

# convention -> (side, which warnings count), from each convention's program sentence
MAP = {
    # "every theorem hypothesis / typeclass binder that appears in neither the statement nor the proof"
    "C8": ("B", ["binder"]), "C458": ("B", ["binder"]), "C499": ("B", ["binder"]),
    "C558": ("B", ["binder"]), "C622": ("B", ["binder"]), "C694": ("B", ["binder"]),
    "C751": ("B", ["binder"]), "C511": ("B", ["binder"]),
    # "every unused variable, hypothesis, local have/let" (binders and proof-local names)
    "C214": ("B", ["binder", "local"]), "C252": ("B", ["binder", "local"]),
    "C627": ("B", ["binder", "local"]),
    # "every location reported by the unusedHavesSuffices and unused-variables linters"
    "C63": ("B", ["binder", "local", "unusedHavesSuffices"]),
    # multiGoal linter (A and B use the same program)
    "C39": ("AB", ["multiGoal"]),
    # unused `variable` declarations
    "C456": ("B", ["unusedSectionVars"]), "C515": ("B", ["unusedSectionVars"]),
    # uses of deprecated declarations
    "C675": ("B", ["deprecated"]),
    # simpNF
    "C152": ("B", ["simpNF"]), "C157": ("AB", ["simpNF"]), "C310": ("B", ["simpNF"]),
    "C542": ("B", ["simpNF"]), "C643": ("B", ["simpNF-loop"]),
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


def binder_spans(text):
    """(start offset, end offset) of each declaration's binder region (keyword .. statement colon)."""
    code, _ = mask_code(text)
    return [(m.start(), header_end(code, m.end())) for m in RX_DECL.finditer(code)]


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


def decl_lines(repo, rel):
    """name -> line, from the file text (`theorem foo`, `lemma foo`, `def foo`, ...)."""
    text = (pathlib.Path(repo) / rel).read_text()
    out = {}
    for m in re.finditer(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                         r"(?:theorem|lemma|def|abbrev|instance)\s+([\w.']+)", text):
        out.setdefault(m.group(1), text.count("\n", 0, m.start()) + 1)
    return out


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
            events.append((k, line, col, msg.splitlines()[0][:200]))
        lint, lint_out = batteries_lint(repo, module, a.timeout)
        problem = problem or lint_problem(lint_out, lint)
        where = decl_lines(repo, rel)
        for linter, decl, msg in lint:
            short = decl.split(".")[-1]
            line = where.get(decl, where.get(short, 0))
            k = linter
            if linter == "simpNF" and re.search(r"loop|maximum recursion|max.*steps", msg, re.I):
                k = "simpNF-loop"
            if linter == "unusedArguments":
                k = "binder"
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
