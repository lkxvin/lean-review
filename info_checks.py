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
Text checks (Python, no Lean):
  C238 B  `specialize h …` where `h` is used exactly once afterwards in the same declaration
  C309 B, C313 B  a structure literal setting a field `f := v.f` (the same-named field of
          another value) instead of `{ v with … }`; the value's type is not checked.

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
"confirm" are empty; the three text checks still run.

Usage (inside WSL): python info_checks.py <repo> <file> [--out out.json]
"""
import argparse
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from trial_edits import RX_QUALIFIER, RX_QUALIFIER_SKIP, decl_spans, mask_code   # noqa: E402  (mask_code: the study's)

SCRIPT = HERE / "lean" / "InfoFacts.lean"
SLOTS = {"C18": "B", "C26": "B", "C559": "A", "C272": "A", "C283": "A", "C133": "B",
         "C354": "B", "C238": "B", "C309": "B", "C313": "B", "C263": "full",
         "C770": "full",
         "C598": "full",
         "C609": "full",
         "C205": "A",
         "C722": "full"}
TEXT_CHECKS = ("C238", "C309", "C313")     # Python text checks: they do not need Lean


def info_facts(repo, rel, timeout):
    r = subprocess.run(["lake", "env", "lean", "--run", str(SCRIPT), rel], cwd=repo,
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
    hits = {"C238": set(), "C309": set(), "C313": set()}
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
    lines, refine = sort_facts(facts, text)
    for c, ls in text_checks(text).items():
        lines[c] |= ls

    out = {"file": rel, "infofacts": status, "finished": problem is None, "problem": problem or "",
           "facts": len(facts), "conventions": {}}
    for cid, side in SLOTS.items():
        ls = sorted(lines[cid])
        text_only = cid in TEXT_CHECKS
        method = "text search (new)" if text_only else "Lean info tree"
        out["conventions"][cid] = {side: {
            "status": "not run", "method": method, "flagged": [],
            "reason": f"info tree step failed: {problem}"} if problem and not text_only else {
            "status": "flags" if ls else "pass", "method": method,
            "flagged": [{"line": l, "col": 0} for l in ls],
            "approx": "new check, not from the study; see lean-review/info_checks.py"}}
    if problem:
        out["refine"], out["exact"], out["confirm"] = {}, {}, {}
    else:
        out["refine"] = refine
        c36 = nested_by(facts, text)
        out["exact"] = {"C36": {"A": c36}} if c36 else {}
        out["confirm"] = {"C261": {"B": redundant_qualifiers(facts, text),
                                   "why": "without the qualifier the name resolves to the same "
                                          "constant and to nothing else (Lean info tree)"}}
    js =json.dumps(out, indent=2, ensure_ascii=False)
    if a.out:
        pathlib.Path(a.out).write_text(js)
    else:
        print(js)


if __name__ == "__main__":
    main()
