#!/usr/bin/env python3
"""Info-tree and text checks for the remaining `[elaboration]` conventions, on ONE Lean file.

New, not from the convention study (the study marked these slots `[elaboration]`). Facts come
from lean/InfoFacts.lean, which re-checks the file with Lean's info tree on:

  C18  B  `have` binding data, or `let` binding a proof          (type of each have/let)
  C26  B  `have` binding data (should be `let`)                   (type of each have)
  C559 A  `haveI`/`letI` whose type is not a class, or `have`/`let` whose type is a class
  C272 A  a step introducing a name already in the local context, or a name bound in a term
          (`fun n =>`, `∀ n,`, a match pattern) inside a declaration's body while another `n`
          is in scope  (shadowing)
  C283 A  a numeral elaborated with no expected type, typed `ℕ`   (the default instance);
          not an exponent, i.e. not directly after `^` (see sort_facts)
  C133 B  a `simp`/`dsimp`/`rw` step after which goals and hypotheses are unchanged
  C354 B  a data (non-proof) structure field whose name has `_` or starts uppercase (at the
          field's line; a class's fields too)
  C263 full  a `have` introducing data, a `let` introducing a proof, or a `haveI`/`letI`
          introducing a non-class type; term and tactic forms (programs for the bin 1 slots
          the study left unsupported)
  C770 full  a `∀` whose type is a type (`Type u`), or a `Π` whose type is a proposition; a
          `Sort u` that may be either is not flagged (same request)
  C598 full  a `match`/`cases`/`rcases`/`obtain` (also `let ⟨x⟩ :=`, `fun ⟨x⟩ =>`) splitting a
          term whose type is a class that holds data; a class that is a proposition
          (`Nonempty α`, `Fact p`) is not flagged
  C609 full  a structure or class declared in the file two of whose `extends` parents bring a
          field of the same name (same request)
  C205 A  the last tactic step on a concrete numeral goal (`4 ^ 4 < 4 * centralBinom 4`, a
          relation with numerals and no variable), when it is not a written `norm_num`; added to
          the study's program (program_checks.py LINT_ADDS), which sees only goals written out
  C722 full  a line using a name, notation, tactic, command, attribute or instance whose module
          the file does not import itself. Read literally ("directly imported"): a module that
          arrives through another import counts as missing, also when that import is a
          `public import`. An instance, which is not written, is placed at the declaration using it.
          Mathlib relies on such imports in nearly every file, so expect many flags.
Programs for conventions the study left to the AI alone (decl_checks quotes each sentence and says
how it is read; an A program must find every violation, a B flag must be a real one):
  C14  A  a `have` or lemma that may be used exactly once          C486 A  any declaration
  C91  A  an equality between terms of a class (instances)
  C106 A, B  a `@[simp]` lemma with a parameter its left-hand side does not give
  C108 B  ... whose right-hand side contains its left-hand side (a loop)
  C131 B  ... that only rearranges it
  C142 B  ... whose right-hand side brings its coercion back
  C129 B  `initialize_simps_projections` before the `FunLike`/`CoeFun` instance
  C134 B  `@[norm_cast]` with no coercion on the left (Lean itself refuses nearly all of these)
  C140 B  a new predicate or set with no `↔` lemma in the file
  C246 B  a binder repeating a `variable` in scope, letter for letter
  C399 B  a backticked span with a space in it that Lean cannot read
  C400 B, C527 B  a new `def` (C527: or structure) that no lemma mentions
  C514 B  a decidability, finiteness or nonemptiness assumption a definition never uses
  C583 B  a decidability assumption a statement does not use (`Nontrivial` and `Fact` are left to
          the AI: without them the statement may be false)
  C588 B  a class of laws only, not declared `: Prop`
  C783 B  `synthInstance` in a loop on something the loop does not change
  C693 B, C723 B, C732 B  an import `lake shake` reports as unused, with Mathlib's settings. It
          needs a compiled project whose files start with `module`; otherwise "not run".
Text checks (Python, no Lean):
  C238 B  `specialize h …` where `h` is used exactly once afterwards in the same declaration
  C309 B, C313 B  a structure literal setting a field `f := v.f` (the same-named field of
          another value) instead of `{ v with … }`; the value's type is not checked.
  C730 B  an `#align` whose target is a `private` declaration of the file

Output: the same shape as lean_linters.py, for program_checks.py --lint, plus "refine": locations
Lean shows are not violations, which program_checks.py removes from an A program's flags
(C26: tactic `have`s whose type is a proposition; C166, C98, C38: rw/simp steps whose rewrite
list holds nothing the A sentence names, see REWRITE_REFINE), and "exact": an A result that
replaces the study's approximate program (C36: nested `by` blocks, see nested_by), and "confirm":
the trial-edit flags Lean confirms, which program_checks.py keeps as B flags (C261, see
redundant_qualifiers).

Lean's facts count only if InfoFacts.lean finished: its closing line `infofacts: N trees,
E errors` is there with E = 0, and every fact line can be read (info_problem). Otherwise, or on a
timeout or crash, every Lean slot is "not run" with the reason, and "refine", "exact" and
"confirm" are empty; the four text checks still run.

Usage (inside WSL): python info_checks.py <repo> <file> [--out out.json]
"""
import argparse
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from export_decls import module_name, other_lean_files   # noqa: E402
from trial_edits import RX_QUALIFIER, RX_QUALIFIER_SKIP, decl_spans, mask_code   # noqa: E402  (mask_code: the study's)

SCRIPT = HERE / "lean" / "InfoFacts.lean"
SLOTS = {"C18": "B", "C26": "B", "C559": "A", "C272": "A", "C283": "A", "C133": "B",
         "C354": "B", "C238": "B", "C309": "B", "C313": "B", "C263": "full",
         "C770": "full",
         "C598": "full",
         "C609": "full",
         "C205": "A",
         "C722": "full",
         "C14": "A", "C91": "A", "C106": "A", "C486": "A",
         "C108": "B", "C129": "B", "C131": "B", "C134": "B", "C140": "B", "C142": "B", "C246": "B",
         "C399": "B", "C400": "B", "C514": "B", "C527": "B", "C583": "B", "C588": "B", "C730": "B",
         "C783": "B", "C693": "B", "C723": "B", "C732": "B"}
SECOND_SLOT = {"C106": ("B", "C106 B")}    # a convention with two programs here: slot, key in `lines`
TEXT_CHECKS = ("C238", "C309", "C313", "C730")     # Python text checks: they do not need Lean
SHAKE = ("C693", "C723", "C732")           # `lake shake` (its own Lean run, see shake)


def info_facts(repo, rel, timeout):
    # the backticked spans of the comments (C399), which InfoFacts.lean tries to read as Lean
    with tempfile.TemporaryDirectory() as tmp:
        spans = pathlib.Path(tmp) / "spans.jsonl"
        spans.write_text("".join(json.dumps(s, ensure_ascii=False) + "\n"
                                 for s in backtick_spans((repo / rel).read_text())))
        r = subprocess.run(["lake", "env", "lean", "--run", str(SCRIPT), rel, str(spans)], cwd=repo,
                           capture_output=True, text=True, timeout=timeout)
    # every fact line must be read; one that is not raises (it used to be skipped silently)
    facts = [json.loads(ln) for ln in r.stdout.splitlines() if ln.startswith("{")]
    return facts, r.stderr.strip().splitlines()[-1:] if r.stderr.strip() else []


# InfoFacts.lean's last act is to print this line (lean/InfoFacts.lean, end of `main`)
RX_DONE = re.compile(r"infofacts: (\d+) trees, (\d+) errors")


def info_problem(status):
    """Why InfoFacts.lean's facts cannot be trusted, or None: its closing line must be there, with 0 errors."""
    m = RX_DONE.fullmatch(status[0]) if status else None
    if not m:
        return "InfoFacts.lean printed no closing line ('infofacts: N trees, E errors')"
    if int(m.group(2)):
        return f"Lean found {m.group(2)} errors while re-checking the file"
    return None


def text_checks(text):
    code, _ = mask_code(text)
    hits = {"C238": set(), "C309": set(), "C313": set(), "C730": private_aligns(code)}
    decl_starts = [m.start() for m in re.finditer(r"(?m)^(?=\S)", code)] + [len(code)]

    def decl_end(pos):
        return next(s for s in decl_starts if s > pos)

    for m in re.finditer(r"\bspecialize[ \t]+([\w'₀-₉]+)", code):
        h = m.group(1)
        rest = code[m.end():decl_end(m.end())]
        uses = len(re.findall(rf"(?<![\w.']){re.escape(h)}(?![\w'])", rest))
        if uses == 1:
            hits["C238"].add(code.count("\n", 0, m.start()) + 1)
    for m in re.finditer(r"(?<![\w.'])([a-z_][\w']*)[ \t]*:=[ \t]*([\w'₀-₉]+)\.\1(?![\w'])", code):
        ln = code.count("\n", 0, m.start()) + 1
        # only inside a structure literal `{ ... }` (an open `{` before it on the line or above)
        before = code[max(0, m.start() - 400):m.start()]
        if before.count("{") > before.count("}"):
            hits["C309"].add(ln)
            hits["C313"].add(ln)
    return hits


RX_TICKS = re.compile(r"`([^`\n]+)`")


def backtick_spans(text):
    """C399: every `span` of a comment or docstring worth reading as Lean, as [line, column, text].
    Left out, because a failure there would not show a violation: a span without a space (a name, a
    symbol, a file), lines inside a fenced code block, and lines whose backticks do not pair up on
    the line (a span broken over two lines, or a doubled backtick)."""
    code, _ = mask_code(text)              # comments and strings are blanked, positions kept
    out, fenced = [], False
    for i, (row, kept) in enumerate(zip(text.split("\n"), code.split("\n")), 1):
        if row.lstrip(" -/!*").startswith("```"):
            fenced = not fenced
            continue
        if fenced or "``" in row or row.count("`") % 2:
            continue
        for m in RX_TICKS.finditer(row):
            s = m.group(1)
            if " " in s.strip() and not kept[m.start():m.end()].strip() and '"' not in row[:m.start()]:
                out.append([i, m.start() + 1, s.strip()])
    return out


RX_ALIGN = re.compile(r"(?m)^#align[ \t]+\S+[ \t]+(\S+)")
RX_PRIVATE = re.compile(r"(?m)^(?:@\[[^\]]*\][ \t]*)*[^\n]*?\bprivate[ \t]+(?:\w+[ \t]+)*?"
                        r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)[ \t]+"
                        r"([^\s:({\[]+)")


def private_aligns(code):
    """C730 B: "Flag every `#align` whose target is a `private` declaration": the lines of `#align`
    commands whose target ends in the written name of a `private` declaration of the file, when no
    other declaration of the file has that last name."""
    private = set(RX_PRIVATE.findall(code))
    out = set()
    for m in RX_ALIGN.finditer(code):
        t = m.group(1)
        if any(t == p or t.endswith("." + p) for p in private):
            out.add(code.count("\n", 0, m.start()) + 1)
    return out


def word(name):
    """The last part of a declaration's name as a whole word."""
    return re.compile(r"(?<![\w'])" + re.escape(name.split(".")[-1]) + r"(?![\w'])")


RX_IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+(?:all[ \t]+)?([^\s]+)")


def files_importing(repo, rel):
    """The text of every other .lean file of the repo that imports `rel`, directly or through other
    files of the repo: only these can mention its declarations."""
    texts, importers = {}, {}
    if rel.startswith(".."):               # not a file of the repo (the excerpt tests)
        return []
    for r, t in other_lean_files(repo, rel):
        texts[module_name(r)] = t
        for m in RX_IMPORT.findall(t[:t.find("/-!")] if "/-!" in t else t):
            importers.setdefault(m, []).append(module_name(r))
    seen, todo = set(), [module_name(rel)]
    while todo:
        for m in importers.get(todo.pop(), []):
            if m not in seen:
                seen.add(m)
                todo.append(m)
    return [texts[m] for m in seen]


def used_once_haves(code):
    """C14 A, the `have` half: "every `have` ... that is referenced exactly once". The names a `have`
    introduces (`this` when it has none), counted in the rest of its declaration. Counting names is
    not exact, so in doubt it is flagged (an A program must find every one): when the name is also
    bound or used elsewhere in the declaration, one mention or more is enough."""
    out = set()
    starts = [m.start() for m in re.finditer(r"(?m)^(?=\S)", code)] + [len(code)]
    for m in re.finditer(r"(?<![\w.'])have(?![\w'])[ \t]*(⟨[^:=]*?⟩|[^\s:({\[⟨]+)?", code):
        begin = max((s for s in starts if s <= m.start()), default=0)
        end = next(s for s in starts if s > m.start())
        written = m.group(1) or ""
        names = re.findall(r"[^\W\d][\w'₀-₉]*", written) if written.startswith("⟨") else \
            [written] if re.match(r"[^\W\d]", written) else ["this"]
        for h in names:
            rx = rf"(?<![\w.']){re.escape(h)}(?![\w'])"
            rest = code[m.end():end]
            every = len(re.findall(rx, rest))
            # `(h := x)` or a field `h := x` names something else
            sure = every - len(re.findall(rx + r"[ \t]*:=", rest))
            elsewhere = re.search(rx, code[begin:m.start()]) or re.search(
                r"[({⦃∀∃λ][^\n:=]*?" + rx + r"[^\n:=]*:", rest) or re.search(
                r"\b(?:have|let|suffices|haveI|letI|set|obtain|rcases|rintro|intro|fun|cases|induction|next|case"
                r"|rename_i|with|by_cases)\b[^\n:=]*?" + rx, rest) or re.search(
                r"(?<!<)\|(?!>)[^\n:=]*?" + rx + r"|⟨[^:=]*?" + rx + r"[^:=]*?⟩[ \t]*(?::=|=>)", rest)
            if h == "this":
                elsewhere = elsewhere or len(re.findall(r"(?<![\w.'])have[ \t]*:", code[begin:end])) > 1
            if every >= 1 and (sure <= 1 or elsewhere):
                out.add(code.count("\n", 0, m.start()) + 1)
    return out


def decl_checks(facts, text, repo, rel):
    """The conventions read from InfoFacts.lean's facts about whole declarations ("decl", "ref",
    "simp_attribute", "class_eq", "redeclared", "loop_synth", "unreadable"). Each comment quotes the
    program sentence of conventions_sorted.json."""
    lines = {c: set() for c in SLOTS}
    lines["C106 B"] = set()
    code, _ = mask_code(text)
    src = text.split("\n")
    decls = [f for f in facts if f["kind"] == "decl"]
    refs = {}
    for f in facts:
        k, ln = f["kind"], f["line"]
        if k == "ref":
            refs.setdefault(f["name"], set()).add((ln, f["col"]))
        elif k == "class_eq":
            lines["C91"].add(ln)
        elif k == "redeclared":
            # C246: "every declaration binder redeclaring a variable or typeclass already in scope"
            lines["C246"].add(ln)
        elif k == "loop_synth":
            # C783: "every `synthInstance`/`synthInstanceQ` call inside a loop body whose arguments
            # do not depend on the loop variable"
            lines["C783"].add(ln)
        elif k == "unreadable":
            # C399: "every backticked span in docstrings and comments that fails to parse as a Lean
            # identifier or term"
            lines["C399"].add(ln)
        if k in ("decl", "simp_attribute") and f.get("simp"):
            # C106 A: "every `@[simp]` lemma with a parameter not determined by its left-hand side
            # or with a variable head"; B: "... with an explicit data parameter absent from its
            # left-hand side"
            if f["free"]:
                lines["C106"].add(ln)
            if k == "decl" and not f["written"]:
                continue               # made by `@[simps]` or `@[to_additive]`: only the A program
            if f["absent"]:
                lines["C106 B"].add(ln)
            # C108: "every `@[simp]` lemma in which some variable occurs more often on the RHS than
            # the LHS, or whose RHS contains its LHS". Only the second half, a real loop: Mathlib has
            # many good simp lemmas of the first kind (`b ⊔ c < a ↔ b < a ∧ c < a`), and a B flag
            # must be a real violation. The AI judges the first kind.
            if f["loops"]:
                lines["C108"].add(ln)
            # C131: "every global `@[simp]` lemma whose two sides are permutations of each other"
            if f["perm"] and f["simp_global"]:
                lines["C131"].add(ln)
            # C142: "every coercion @[simp] lemma whose right-hand side contains an instance of its
            # left-hand-side pattern"
            if f["coe_again"]:
                lines["C142"].add(ln)
    wanted = {}                     # declarations whose uses in other files decide
    for f in decls:
        ln, name = f["line"], f["name"]
        named = f["written"] or f["instance"]        # not one `@[simps]` or `@[to_additive]` made
        if f["class_eq"]:
            # C91: "every statement or `have` asserting equality between terms of a typeclass type"
            lines["C91"].add(ln)
        if f.get("norm_cast_no_coe") and named:
            # C134: "every lemma tagged @[norm_cast] whose left-hand side contains no coercion"
            lines["C134"].add(ln)
        if f.get("decidable_unused") and named and not f["instance"]:
            # C583: "every `DecidableEq`, `DecidablePred`, `Decidable`, `Nontrivial`, or `Fact`
            # binder in a statement that does not occur in the statement's type". Only the decidable
            # ones: `classical` always gives them inside the proof, while a theorem may be false
            # without its `Nontrivial` or `Fact`, and then the flag would be wrong.
            lines["C583"].add(ln)
        if f.get("prop_class"):
            # C588: "every `class` declared without `: Prop` whose fields are all propositions"
            lines["C588"].add(ln)
        # not an `alias` (a second name), nor part of a Lean tool
        new = f["written"] and not f["tool"] and not re.search(r"\balias[ \t]+$", src[ln - 1][:f["col"]])
        plain_def = new and f["decl"] == "def" and not (f["private"] or f["instance"] or f["projection"]
                                                or f["abbrev"])
        if f["decl"] == "def" and f["written"] and not f["instance"] and f["instance_unused"]:
            # C514: "every decidability, finiteness or nonemptiness instance binder on a definition
            # that its body never uses"
            lines["C514"].add(ln)
        if plain_def and f["result"] in ("prop", "set") and not f["characterized"]:
            # C140: "every new Set-valued or Prop-valued definition with no lemma of the form
            # x ∈ S ↔ … or foo x ↔ … in the file" (any `↔` or `=` naming it on a side counts)
            lines["C140"].add(ln)
        if (plain_def or (new and f.get("structure") and not f["private"])) and not f["mentioned"]:
            # C400: "every new def that no lemma in the codebase mentions"; C527: "every new
            # definition or structure that no lemma in the codebase mentions"
            wanted.setdefault(name, []).append((ln, "no lemma", plain_def))
        if not f["projection"]:
            # C14: "every `have` or helper lemma that is referenced exactly once"; C486: "every new
            # declaration referenced exactly once in the codebase"
            wanted.setdefault(name, []).append((ln, "once", f["lemma"]))
    others = files_importing(repo, rel) if wanted else []
    for name, asks in wanted.items():
        rx = word(name)
        last = name.split(".")[-1]
        elsewhere = sum(len(rx.findall(t)) for t in others if last in t)    # `in` first: much faster
        sure = len(refs.get(name, ()))                         # uses Lean read in this file
        here = max(sure, len(rx.findall(code)) - 1)            # the word, but for the declaration
        for ln, what, flag in asks:
            if what == "no lemma":
                # the word anywhere in a file that can use it counts as a mention: fewer flags
                if elsewhere == 0:
                    lines["C527"].add(ln)
                    if flag:
                        lines["C400"].add(ln)
            elif sure <= 1 <= here + elsewhere:
                # the true number of uses is between `sure` and `here + elsewhere`: once is possible
                lines["C486"].add(ln)
                if flag:
                    lines["C14"].add(ln)
    if facts:
        # both counts, so that neither can miss one: names in the text, and variables in Lean's info
        # tree (`have h := e; simp at h; exact h` names `h` twice but uses what was proved once)
        lines["C14"] |= used_once_haves(code)
        rows = code.split("\n")
        for f in facts:
            if f["kind"] == "used_once" and f["line"] <= len(rows):
                row, c = rows[f["line"] - 1], f["col"]
                if re.search(r"(?<![\w.'])have[ \t]*(?:⟨[^:=]*)?$", row[:c]) or re.match(r"have\b", row[c:]):
                    lines["C14"].add(f["line"])
    # C129: "every `initialize_simps_projections` for a structure that precedes its FunLike/CoeFun
    # instance" (structures of this file only: another file's may already have an instance)
    first = {}
    for f in decls:
        if f.get("function_instance_of"):
            s = f["function_instance_of"]
            first[s] = min(first.get(s, f["line"]), f["line"])
    here = {f["name"] for f in decls if f.get("structure")}
    for m in re.finditer(r"(?m)^[ \t]*initialize_simps_projections\??[ \t]+([^\s(]+)", code):
        ln = code.count("\n", 0, m.start()) + 1
        fits = [s for s in here if s == m.group(1) or s.endswith("." + m.group(1))]
        if len(fits) == 1 and ln < first.get(fits[0], 0):
            lines["C129"].add(ln)
    return lines


# Mathlib's own settings for `lake shake` (.github/workflows/shake.yaml)
SHAKE_OPTIONS = ["--add-public", "--keep-implied", "--keep-prefix"]


def shake(repo, rel, timeout):
    """`lake shake` on the file's module: (its exit code, its output)."""
    r = subprocess.run(["lake", "shake", "--force", "--gh-style", *SHAKE_OPTIONS, module_name(rel)],
                       cwd=repo, capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout + r.stderr


def removable_imports(repo, rel, timeout):
    """C693, C723, C732 B: "Flag every import reported as removable by `lake exe shake`" (now
    `lake shake`). Returns (lines of the file's removable imports, problem or None). It checks the
    whole project below the module; only the lines of this file are read. An import it would only
    write differently (the same module, `public` or not) is not counted."""
    text = (repo / rel).read_text()
    if not re.search(r"(?m)^module\b", mask_code(text)[0]):
        return set(), "`lake shake` only works on files that start with `module`"
    try:
        _, out = shake(repo, rel, timeout)
    except subprocess.TimeoutExpired:
        return set(), f"`lake shake` ran past the {timeout} s limit"
    if re.search(r"(?m)^(?:error|uncaught exception)", out):
        return set(), "`lake shake` failed: " + re.search(r"(?m)^(?:error|uncaught)[^\n]*", out).group(0)[:200]
    path, src, hits, mine, added = str(repo / rel), text.split("\n"), set(), False, set()
    for row in out.split("\n"):
        m = re.match(r"(.+\.lean):(\d+):\d+: warning: unused import", row)
        if m and m.group(1) in (path, rel, "./" + rel):
            hits.add(int(m.group(2)))
        if re.fullmatch(r"\S.*\.lean:", row):
            mine = row[:-1] in (path, rel, "./" + rel)
        elif mine and row.startswith("  add #["):
            added |= set(re.findall(r"import (?:all )?([^\s,\]]+)", row))
    kept = set()
    for ln in hits:
        m = RX_IMPORT.match(src[ln - 1]) if ln <= len(src) else None
        if m and m.group(1) not in added:
            kept.add(ln)
    return kept, None


def field_line(f, text):
    """C354: the line of a structure field (InfoFacts.lean "field" fact). Lean gives the line of
    the structure's or class's name (0 in facts from older versions: then it is looked up in the
    text, `structure`/`class` + its last name part); the field's own line is the first line of
    the structure's block below it that declares the field (`name : …`, `(name : …)`,
    `a name : …`). A field the block does not write (inherited by `extends`) keeps the
    structure's line; a structure not found gives 0 (the whole file)."""
    code, _ = mask_code(text)
    src = code.split("\n")
    ln = f["line"]
    if not ln:
        short = f["structure"].split(".")[-1]
        m = re.search(rf"(?m)^(?:\S+[ \t]+)*(?:structure|class)[ \t]+{re.escape(short)}(?![\w'])",
                      code)
        if not m:
            return 0
        ln = code.count("\n", 0, m.start()) + 1
    name = re.escape(f["name"])
    rx = re.compile(rf"[ \t]+[(\[{{⦃]?[ \t]*(?:[^\W\d][\w'₀-₉]*[ \t]+)*{name}(?![\w'₀-₉])[^\n:]*:")
    for i in range(ln, len(src)):                 # the lines after the name's line, 0-based
        if src[i][:1].strip():                   # the next command (a line at column 0)
            break
        if rx.match(src[i]):
            return i + 1
    return ln


def sort_facts(facts, text):
    """InfoFacts.lean's facts -> ({convention: flagged lines}, refine).
    refine = locations Lean shows are NOT violations, for program_checks.py to remove from an A
    program's flags: {convention: {"A": [{"line", "col"}], "why": reason}}."""
    lines = {c: set() for c in SLOTS}
    have_props = {}      # tactic `have` position -> is each name it introduces a proposition?
    steps = {}           # rw/simp step position -> every run of it Lean reported
    ariths = {}          # arithmetic tactic position -> every run of it Lean reported
    bindings = {}        # have/let/haveI/letI position -> each name it introduces (C263)
    parents = {}         # (structure declared in the file, its line) -> fields of each parent (C609)
    src = text.split("\n")
    starts = [0]
    for row in src:
        starts.append(starts[-1] + len(row) + 1)
    bodies = [(ps, e) for _, _, _, ps, e, _ in decl_spans(mask_code(text)[0], text) if ps is not None]

    def in_body(ln, col):
        """Is line `ln`, column `col` inside a theorem/def/instance/abbrev body (after `:=`)?"""
        if not 1 <= ln <= len(src):
            return False
        pos = starts[ln - 1] + col
        return any(ps <= pos < e for ps, e in bodies)

    for f in facts:
        k, ln = f["kind"], f["line"]
        if k == "rewrite":
            steps.setdefault((ln, f["col"]), []).append(f)
        elif k == "arith":
            ariths.setdefault((ln, f["col"]), []).append(f)
        elif k == "local":
            inst = re.search(r"HaveI|LetI|haveI|letI", f["tactic"]) is not None
            if not inst and not f["is_let"]:
                have_props.setdefault((ln, f["col"]), []).append(f["prop"])
            if not inst and not f["is_let"] and not f["prop"]:
                # C18 "`have` for facts": `have ⟨q, hq⟩ := h` takes apart a proof of an existence
                # statement, which is a fact, even though a name it introduces (q) is data
                written = src[ln - 1][f["col"]:] if 1 <= ln <= len(src) else ""
                if not re.match(r"have\s*⟨", written):
                    lines["C18"].add(ln)
                lines["C26"].add(ln)
            if not inst and f["is_let"] and f["prop"]:
                lines["C18"].add(ln)
            if (inst and not f["class"]) or (not inst and f["class"]):
                lines["C559"].add(ln)
        elif k == "binding":
            # Only bindings written in the source: code a command generates (e.g. `notation`
            # makes a hidden `have`) has the command's position, where the word is not written.
            # the whole word: `let_expr` (a different command that expands to a `let`) is not `let`
            if ln <= len(src) and re.match(rf"{f['word']}(?![\w'])", src[ln - 1][f["col"]:]):
                bindings.setdefault((ln, f["col"], f["word"]), []).append(f)
        elif k == "pi":
            # C770: "every `∀` binder whose body is type-valued and every `Π` binder whose body
            # is a proposition". Lean reads `Π` as `∀`, so the written symbol is read here.
            written = src[ln - 1][f["col"]:] if ln <= len(src) else ""
            if ((written.startswith(("∀", "forall")) and f["sort"] == "type")
                    or (written.startswith(("Π", "Pi ")) and f["sort"] == "prop")):
                lines["C770"].add(ln)
        elif k == "parent":
            parents.setdefault((f["structure"], ln), []).append(set(f["fields"]))
        elif k == "split":
            # C598: "every match, cases, rcases, obtain, or anonymous-constructor pattern whose
            # scrutinee is an instance argument or has a class type". Classes that are
            # propositions are left out: splitting `h : Nonempty α` to get an element is the
            # standard use, and has none of the problems of taking a data instance apart.
            if f["class"] and not f["prop"]:
                lines["C598"].add(ln)
        elif k == "shadow":
            # a name bound in a term counts only inside a declaration's body (after its `:=`):
            # in a header, `(C : Type u)` or `{s : Set α}` redeclares a section `variable`,
            # which Mathlib does all the time (9 -> 131 C272 lines on 22 Mathlib
            # files without this rule)
            if f.get("term") and not in_body(ln, f["col"]):
                continue
            lines["C272"].add(ln)
        elif k == "numeral":
            # A judgement, not a proof: an exponent (`x ^ 2`) is
            # not flagged. Its type ℕ is chosen by Mathlib's default instance for powers
            # (`Monoid.Pow`), not by the default `Nat` instance for numerals that the A sentence
            # names. To flag exponents again, delete this `if`.
            before = src[ln - 1][:f["col"]] if ln <= len(src) and "col" in f else ""
            if not before.rstrip().endswith("^"):
                lines["C283"].add(ln)
        elif k == "indirect":
            # C722: "every used declaration, notation, attribute, tactic, or instance whose
            # providing module is not directly imported by the file"
            lines["C722"].add(ln)
        elif k == "noop":
            lines["C133"].add(ln)
        elif k == "numgoal":
            # C205 A: "every concrete-numeral arithmetic goal not closed by norm_num": the step
            # that finishes such a goal, unless it is a written `norm_num` (InfoFacts.lean numGoals)
            if not f["norm_num"]:
                lines["C205"].add(ln)
        elif k == "field" and not f["prop"]:
            name = f["name"]
            if "_" in name or name[:1].isupper():
                lines["C354"].add(field_line(f, text))
    # C263: "every have introducing non-Prop data, let introducing a Prop, and letI/haveI
    # introducing a non-class type". A pattern (`let ⟨b, hb⟩ := h`) introduces several names; it
    # is flagged only when every one is the wrong kind, so a mix of data and proofs, which no
    # keyword fits, is fine.
    def wrong(w, f):
        return ((w == "have" and not f["prop"]) or (w == "let" and f["prop"])
                or (w in ("haveI", "letI") and not f["class"]))
    for (ln, _, w), names in bindings.items():
        # a `_` in a pattern discards that part: it introduces no name (Lean: "[anonymous]")
        names = [f for f in names if f["name"] != "[anonymous]"]
        if names and all(wrong(w, f) for f in names):
            lines["C263"].add(ln)
    # C609: "every structure or class whose `extends` parents share a field name"
    # (line: the structure's declaration, as Lean recorded it)
    for (name, ln), sets in parents.items():
        if any(sets[i] & sets[j] for i in range(len(sets)) for j in range(i + 1, len(sets))):
            lines["C609"].add(ln)
    # C26 A: "every `have` binding a non-Prop term"; the study flags every `have` token (type
    # unknown). A `have` all of whose names Lean typed as propositions cannot be a violation.
    prop_haves = sorted(pos for pos, ps in have_props.items() if all(ps))
    refine = {"C26": {"A": [{"line": l, "col": c} for l, c in prop_haves],
                      "why": "tactic `have` whose type is a proposition (Lean info tree)"}}
    # C166, C98, C38 A: the study flags every rw/simp word (what the rewrite list holds is unknown
    # to a text program). A step is removed only when, in every run of it, Lean read every term of
    # its list and none is what the A sentence names.
    for cid, (candidate, why) in REWRITE_REFINE.items():
        clean = sorted(pos for pos, runs in steps.items()
                       if not any(candidate(run) for run in runs))
        refine[cid] = {"A": [{"line": l, "col": c} for l, c in clean], "why": why}
    # C201 A: "Flag every omega/linarith/other arithmetic tactic on Nat or Int goals." The study
    # flags these tactics on every goal (goal types are unknown to a text program). A step is
    # removed only when, in every run of it, Lean shows a goal `a = b` / `a ≤ b` / `a < b` / ...
    # whose numbers have a type other than ℕ or ℤ.
    clean = sorted(pos for pos, runs in ariths.items()
                   if all(r["known"] and not r["nat_int"] for r in runs))
    refine["C201"] = {"A": [{"line": l, "col": c} for l, c in clean],
                      "why": "arithmetic tactic on a goal that is not over ℕ or ℤ (Lean info tree)"}
    return lines, refine


RX_BY = re.compile(r"(?<![\w.'])by(?![\w'])")


def nested_by(facts, text):
    """C36 A, exact: "Flag every `by` block nested inside a term within a tactic proof or inside
    another `by` block." InfoFacts.lean reports every `by` block of the parsed file and whether it
    is written inside a tactic block; the nested ones are flagged, at the `by`.
    Returns the A result, or None when Lean's `by` blocks are not exactly the `by` words of the
    text (Lean did not run, or parsed the file differently); the study's regex result then stays."""
    code, _ = mask_code(text)
    words = {(code.count("\n", 0, m.start()) + 1, m.start() - code.rfind("\n", 0, m.start()) - 1)
             for m in RX_BY.finditer(code)}
    blocks = {(f["line"], f["col"]): f["nested"] for f in facts if f["kind"] == "by"}
    if words != set(blocks):
        return None
    nested = sorted(pos for pos, inside in blocks.items() if inside)
    return {"status": "flags" if nested else "pass", "method": "Lean syntax tree",
            "flagged": [{"line": l, "col": c} for l, c in nested],
            "approx": f"exact: {len(nested)} of the file's {len(blocks)} `by` blocks are inside a "
                      "tactic block (replaces the study's regex)"}


def redundant_qualifiers(facts, text):
    """C261 B: "Same trial-edit: flagged qualifiers are confirmed redundant." A trial edit only
    shows that the file still compiles without the qualifier `X.`. InfoFacts.lean reports, for
    every identifier written with a qualifier, whether the name without its first component
    resolves at that place to the same constant and to nothing else ("qualified").
    Returns [{"line", "edit": "drop X."}], named as trial_edits.py names its edits: the lines and
    qualifiers for which EVERY `X.` the trial edits try on that line is such an identifier. (A
    trial edit records its line and qualifier, not its column, so one unconfirmed `X.` on a line
    leaves the whole line unconfirmed.)"""
    code, _ = mask_code(text)
    same = {}                    # identifier position -> did every reading of it give "same"?
    for f in facts:
        if f["kind"] == "qualified":
            pos = (f["line"], f["col"])
            same[pos] = same.get(pos, True) and f["same"]
    per = {}                     # (line, X) -> is every `X.` on that line confirmed?
    for m in RX_QUALIFIER.finditer(code):
        ln_start = code.rfind("\n", 0, m.start()) + 1
        if RX_QUALIFIER_SKIP.match(code[ln_start:m.start()] + " "):
            continue
        key = (code.count("\n", 0, m.start()) + 1, m.group(1))
        per[key] = per.get(key, True) and same.get((key[0], m.start() - ln_start), False)
    return [{"line": ln, "edit": f"drop {x}."} for (ln, x), ok in sorted(per.items()) if ok]


def uses_all_hypotheses(run):
    return run["star"] or run["tactic"] == "simp_all"      # `simp [*]`, `simp_all`


def unread(run):
    return any(not r["known"] for r in run["rules"])       # a term Lean's info tree does not explain


# convention -> (could this run of a rw/simp step be what the A sentence flags?, reason for removal)
REWRITE_REFINE = {
    # "Flag every rw/simp using a hypothesis of the form x = t or t = x with x a local variable."
    "C166": (lambda run: unread(run) or uses_all_hypotheses(run)
             or any(r["eq_var"] for r in run["rules"]),
             "rw/simp step using no hypothesis of the form x = t (Lean info tree)"),
    # "Flag every `unfold`/`delta` and every definition name passed to rw/simp/dsimp as an
    # equation lemma." A term whose type is a proposition is a lemma or hypothesis, not a definition
    # name. `unfold`/`delta` get no "rewrite" fact, so their flags always stay.
    # A judgement: this removes the flags at steps whose list holds only lemmas
    # (`rw [mem_ball, dist_zero_right]`), although the AI has reported C98 at such steps.
    "C98": (lambda run: unread(run) or any(not r["proof"] for r in run["rules"]),
            "rw/simp/dsimp step whose list holds only proofs, no definition name (Lean info tree)"),
    # "Flag every `rw`/`simp only`/`simp_rw` that rewrites with an Iff-typed lemma."
    "C38": (lambda run: unread(run) or uses_all_hypotheses(run)
            or any(r["iff"] for r in run["rules"]),
            "rw/simp step rewriting with no Iff-typed term (Lean info tree)"),
}


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("repo")
    ap.add_argument("file")
    ap.add_argument("--out", default="")
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--shake-in", default="", metavar="DIR",
                    help="run `lake shake` on DIR/test.lean, a compiled copy of the file in a small "
                         "project of its own (the excerpt tests: their files are in no project)")
    ap.add_argument("--skip", default="", metavar="REASON",
                    help="do not run Lean; every Lean slot is 'not run' with this reason "
                         "(review_file.py, when `lake build` failed); the text checks still run")
    a = ap.parse_args()
    repo = pathlib.Path(a.repo).resolve()
    rel = a.file
    text = (repo / rel).read_text()
    # Lean's facts count only if InfoFacts.lean got to the end (info_problem). Otherwise every
    # Lean slot is "not run", never "pass", and nothing is refined, replaced or confirmed; the
    # three text checks do not need Lean and still run.
    status, problem = [], a.skip or None
    shaken, no_shake = set(), a.skip or None
    pool = ThreadPoolExecutor(1)            # `lake shake` runs at the same time
    if not no_shake:
        if a.shake_in:                      # that small project finds the packages through LEAN_PATH
            os.environ["LEAN_PATH"] = subprocess.run(
                ["lake", "env", "printenv", "LEAN_PATH"], cwd=repo, capture_output=True, text=True,
                timeout=a.timeout).stdout.strip()
        where = (pathlib.Path(a.shake_in).resolve(), "test.lean") if a.shake_in else (repo, rel)
        waiting = pool.submit(removable_imports, *where, a.timeout)
    try:
        if not problem:
            facts, status = info_facts(repo, rel, a.timeout)
            problem = info_problem(status)
    except subprocess.TimeoutExpired:
        problem = f"Lean ran past the {a.timeout} s limit"
    except Exception as e:                  # anything else: say what, do not stop the review
        problem = f"crashed: {type(e).__name__}: {e}"[:300]
    if problem:
        facts = []
    if not no_shake:
        try:
            shaken, no_shake = waiting.result()
        except Exception as e:
            no_shake = f"crashed: {type(e).__name__}: {e}"[:300]
    lines, refine = sort_facts(facts, text)
    for more in (text_checks(text), decl_checks(facts, text, repo, rel)):
        for c, ls in more.items():
            lines.setdefault(c, set()).update(ls)
    for c in SHAKE:
        lines[c] = shaken

    out = {"file": rel, "infofacts": status, "finished": problem is None, "problem": problem or "",
           "facts": len(facts), "conventions": {}}
    slots = [(cid, side, cid) for cid, side in SLOTS.items()] \
        + [(cid, side, key) for cid, (side, key) in SECOND_SLOT.items()]
    for cid, side, key in slots:
        ls = sorted(lines[key])
        text_only = cid in TEXT_CHECKS
        method = "text search (new)" if text_only else "lake shake" if cid in SHAKE else "Lean info tree"
        failed = no_shake if cid in SHAKE else None if text_only else \
            problem and f"info tree step failed: {problem}"
        out["conventions"].setdefault(cid, {})[side] = {
            "status": "not run", "method": method, "flagged": [], "reason": failed} if failed else {
            "status": "flags" if ls else "pass", "method": method,
            "flagged": [{"line": l, "col": 0} for l in ls],
            "approx": "new check, not from the study; see lean-review/info_checks.py"}
    if problem:
        out["refine"], out["exact"], out["confirm"] = {}, {}, {}
    else:
        out["refine"] = refine
        c36 = nested_by(facts, text)
        out["exact"] = {"C36": {"A": c36}} if c36 else {}
        out["confirm"] = {"C261": {"B": redundant_qualifiers(facts, text),
                                   "why": "without the qualifier the name resolves to the same "
                                          "constant and to nothing else (Lean info tree)"}}
    js = json.dumps(out, indent=2, ensure_ascii=False)
    if a.out:
        pathlib.Path(a.out).write_text(js)
    else:
        print(js)


if __name__ == "__main__":
    main()
