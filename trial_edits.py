#!/usr/bin/env python3
"""Trial-edit checks for 38 conventions (TITLES and SIDES below), on ONE Lean file.

The convention study marked these program slots "[trial-edit]" (violation_mapping.json): no
search program can decide them, but editing a copy of the code and recompiling can. For one file
that is cheap. Six are fully mechanical (bin 1; C101, see simp_without_it; C235, see
induction_to_cases),
the others fill an A or B slot of bins 2-4;
`candidates` and `ab_candidates` hold one edit rule per convention. The first five, as examples:

  C300  Prefer `:= rfl` for definitional facts
        Edit each `:= by rfl` to `:= rfl`; flag it if the file still compiles.
  C173  Close solved goals with `exact`
        Edit each tactic `apply`/`refine` to `exact`; flag it if the file still compiles.
  C204  Use `apply` only for backward reasoning that should create subgoals
        Same trial as C173, restricted to `apply`.
  C248  Open namespaces and scopes sparingly   (new, not from the study: the study marked it
        [elaboration]). Drop one name from an `open` line; flag it if the file still compiles.
        Limit: an `open` can change which lemma or instance Lean picks without breaking the
        build; then the removal compiles but the meaning changed (a false flag).
  C568  Remove redundant assumptions implied by stronger ones
        Delete each instance binder `[...]` from a declaration header; flag it if the file still
        compiles (the instance is then synthesized from the others, or was never needed).

Each trial changes ONE place in a temporary copy of the file and asks Lean whether the copy
still compiles, from the repo root, so imports resolve as in the real project. The original file
is never modified. A trial "passes" when Lean reports no error (warnings are allowed).

Three ways to run the trials; all give the same pass/fail (tests/compare_trial_engines.py
runs two of them on a file and compares):

  --engine snapshot (default; speed only). One Lean process, lean/TrialRunner.lean: it loads the
    imports once, checks the original file command by command and keeps the state before every
    command. A copy is identical to the original up to its edit, and Lean checks a file from top
    to bottom, so each copy is checked from the state just before its edit to the first error or
    the end of the file. Copies live in a temporary folder outside the repo. An edit of the
    imports, or any failure of the runner, falls back to the cli engine. The recorded `error` is
    the first error in file order; the cli engine records the first one Lean prints, which can be
    another error of the same copy.
  --engine cli. One `lake env lean <copy>` per compile, with batching: Lean checks each
    declaration on its own, and a theorem's proof cannot change any other declaration (later
    code only sees its statement). So edits that lie inside the PROOFS of DIFFERENT
    theorems/lemmas, and keep the line count, are compiled together in one copy: an edit passes
    iff no error falls inside its own theorem. Everything else (headers, statements, defs,
    instances, imports, `open`, ...) is compiled alone. If a batch shows an error outside its
    theorems, a parse error, or a timeout, all its edits are compiled again one by one.
  --no-batch. The cli engine with every trial compiled alone (the definition of a trial).

Candidates are found on the code with comments and strings blanked out, using `mask_code` from
the convention study (Lean Review's copy study/cov.py), so they match the study's units.

Usage (inside WSL):
  python trial_edits.py <repo> <file> [--out result.json] [--engine snapshot|cli]
                              [--no-batch] [--jobs N] [--timeout S]
"""
import argparse
import concurrent.futures as cf
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
STUDY = HERE / "study"     # copy of the convention study's programs (study/README.md)
sys.path.insert(0, str(STUDY))
from cov import mask_code                              # noqa: E402  (the study's own masking)

TITLES = {
    "C300": "Prefer `:= rfl` for definitional facts",
    "C173": "Close solved goals with `exact`",
    "C204": "Use `apply` only for backward reasoning that should create subgoals",
    "C568": "Remove redundant assumptions implied by stronger ones",
    "C248": "Open namespaces and scopes sparingly",
    # [trial-edit] A/B programs of bins 2-4 (program sentences in conventions_sorted.json)
    "C40": "Prefer `exact` when you already have the term",
    "C96": "Mark genuinely useful canonical lemmas with `@[simp]`",
    "C130": "Prove definitional equalities by `rfl`",
    "C133": "Remove redundant simplification",
    "C137": "Prefer `rfl` for trivial definitional goals",
    "C139": "Use `rw` for a single targeted rewrite",
    "C163": "Use `simp [h]` after `by_cases`",
    "C169": "Keep automation focused and curated",
    "C181": "Prefer `simpa` when simplification closes the goal",
    "C200": "Prefer `fun_prop` for routine function-property goals",
    "C217": "Use `positivity` for positivity and nonnegativity side goals",
    "C218": "Prefer `inferInstance` or `inferInstanceAs` over manual instances",
    "C219": "Prefer `rfl` for definitional equalities",
    "C261": "Drop redundant namespace qualifiers",
    "C279": "Use `_root_` or `nonrec` only to avoid real shadowing",
    "C282": "Keep definitions computable when possible",
    "C302": "Prefer direct terms over redundant wrapper syntax",
    "C447": "Minimize imports and keep dependency direction clean",
    "C452": "Open namespaces and notation only at the narrowest useful scope",
    "C495": "Restrict `meta` to the smallest necessary scope",
    "C525": "Use proposition-level finiteness",
    "C544": "Avoid syntactic tautology lemmas",
    "C553": "Keep imports, parsing, and dependency footprint tidy",
    "C613": "Prefer `AEMeasurable` when full measurability is unnecessary",
    "C656": "Put declarations in the file and module where users will look for them",
    "C664": "Mark noncomputable definitions honestly",
    "C223": "Use `conv` only for genuinely targeted rewriting",
    "C269": "Avoid unnecessary `@` applications and underscore-heavy argument lists",
    "C567": "Avoid duplicate, overlapping, or looping instances",
    "C710": "Use `#synth` to check instance availability, and add only missing instances",
    # new: one check for both, see simp_without_it
    "C101": "Do not add redundant simp lemmas",
    "C157": "Avoid redundant evaluation simp lemmas",
    # new: the study marked it [elaboration]; see induction_to_cases
    "C235": "Prefer `cases` over `induction` when no induction hypothesis is needed",
}
# Which program slot a trial fills, from violation_mapping.json (only slots it marks
# "[trial-edit]"); bin-1 conventions fill `full`. C248 is new (study: [elaboration]).
SIDES = {"C300": "full", "C173": "full", "C204": "full", "C568": "full", "C248": "B",
         "C40": "B", "C96": "B", "C130": "AB", "C133": "A", "C137": "AB", "C139": "B",
         "C163": "B", "C169": "B", "C181": "B", "C200": "B", "C217": "B", "C218": "AB",
         "C219": "AB", "C261": "AB", "C279": "B", "C282": "B", "C302": "B", "C447": "B",
         "C452": "B", "C495": "B", "C525": "B", "C544": "A", "C553": "B", "C613": "B",
         "C656": "B", "C664": "B", "C223": "B", "C269": "B", "C567": "B", "C710": "B",
         "C101": "full", "C157": "AB", "C235": "full"}
CAP = 80   # most trials per edit kind (a file can have hundreds of qualified names)

# `open A B` / `open scoped A B` lines (not `open ... in`, which applies to one command only).
RX_OPEN = re.compile(r"^(open(?:[ \t]+scoped)?)[ \t]+([^\n]*?)[ \t]*$", re.M)

# `:= by rfl` where `rfl` is the whole proof (nothing else on the line after it). `by` and `rfl`
# may be on the next lines (`:= by` / `rfl`, or `:=` / `by rfl`).
RX_BY_RFL = re.compile(r":=\s*by\s+rfl[ \t]*$", re.M)
# A tactic `apply`/`refine` anywhere: at the start of a tactic line, or after `;`, `<;>`, `by`,
# `=>`, `|`, `(` ... (`apply`/`refine` are keywords, so a word not after `.` is the tactic);
# tactic_context_ok skips the places where a failing `exact` would not make the copy fail.
RX_APPLY = re.compile(r"(?<![\w'.])(apply|refine)(?=[ \t])")
# Tactic combinators that go on when the tactic inside them fails (`first` only to its next
# alternative). A trial edit inside them can compile although the edited tactic fails.
RX_FORGIVING = re.compile(r"(?<![\w'.])(try|any_goals|repeat'?|iterate|first)(?![\w'])")


def line_bounds(code, a):
    """(start, end) of the line holding offset `a` (end: the `\\n` or the end of the text)."""
    e = code.find("\n", a)
    return code.rfind("\n", 0, a) + 1, (len(code) if e < 0 else e)


def tactic_context_ok(code, a, e):
    """Can an edit of the tactic at code[a:e] be trusted to break the copy when the edited tactic
    fails? Not inside a syntax quotation, nor under `try`/`any_goals`/`repeat`/`iterate` written
    before it on its line, nor as an alternative of `first` (or `<|>`) that has another
    alternative after it (on its line, or on the next line starting with `|`)."""
    ls, le = line_bounds(code, a)
    before, after = code[ls:a], code[e:le]
    if "`(" in before:
        return False
    words = [m.group(1) for m in RX_FORGIVING.finditer(before)]
    if any(w != "first" for w in words):
        return False
    depth, top = 0, ""                             # `after` outside brackets
    for ch in after:
        depth += ch in "([{⟨⦃"
        depth -= ch in ")]}⟩⦄"
        top += ch if depth <= 0 else " "
    if "<|>" in re.split(r"(?<![\w'.])first(?![\w'])", top)[0]:   # `… <|> other` after it
        return False
    if words or before.rstrip().endswith("|"):     # an alternative of `first`: the last one only
        if "|" in top or re.match(r"\n(?:[ \t]*\n)*[ \t]*\|", code[le:]):
            return False
    return True


# Start of a declaration whose header may hold instance binders.
RX_DECL = re.compile(r"^(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*"
                     r"(theorem|lemma|def|instance|abbrev)\b", re.M)


# C261: a namespace qualifier `X.` in front of a name (`Real.sqrt`, `Function.Injective`), and
# the starts of line after which it is not tried. Also read by info_checks.py
# (`redundant_qualifiers`). Earlier, only lower-case names were tried, so a redundant
# qualifier on a type or structure name (`Function.Injective` inside `namespace Function`) was
# never flagged (C261 bad_2).
RX_QUALIFIER = re.compile(r"(?<![\w.'@`])([A-Z][\w']*)\.(?=[^\W\d])")
RX_QUALIFIER_SKIP = re.compile(r"[ \t]*(?:(?:public|meta)[ \t]+)*"
                               r"(import|open|namespace|end|theorem|lemma|def|instance)\b")


def not_run(why):
    """trial_edits.json when no trial edit ran (`lake build` failed, or this script crashed):
    every convention listed with no flags and the reason; program_checks.py turns their slots
    into "not run" with it, so the report names them instead of "unsupported"."""
    return {"baseline_ok": False, "baseline_error": why,
            "conventions": {c: {"title": t, "sides": SIDES[c], "flagged": []}
                            for c, t in TITLES.items()}, "trials": []}


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


def header_end(code, start):
    """Offset where the binders of the declaration starting at `start` end: the first top-level
    `:` (the statement's colon), or `:=` / `where` for a declaration with no stated type.
    Anything inside brackets is skipped, so `[...]` after this point is part of the statement."""
    depth, i = 0, start
    while i < len(code):
        ch = code[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif depth == 0 and ch == ":":
            return i
        elif depth == 0 and re.match(r"where\b", code[i:i + 6]) and code[i - 1] in " \n":
            return i
        i += 1
    return len(code)


def instance_binders(code):
    """(start, end) of every top-level `[...]` binder in a declaration header."""
    out = []
    for m in RX_DECL.finditer(code):
        end = header_end(code, m.end())
        i, depth = m.end(), 0
        while i < end:
            ch = code[i]
            if ch == "[" and depth == 0:
                j, d = i, 0
                while j < end:
                    d += code[j] == "["
                    d -= code[j] == "]"
                    j += 1
                    if d == 0:
                        break
                out.append((i, j))
                i = j
                continue
            if ch in "({⦃":
                depth += 1
            elif ch in ")}⦄":
                depth -= 1
            i += 1
    return out


def candidates(text, too_many=None):
    """Every trial: (conventions, line, description, edited text). `too_many`, if given, gets
    {convention: places} for each convention with an edit kind past CAP (see ab_candidates)."""
    code, _ = mask_code(text)
    trials = []
    for m in RX_BY_RFL.finditer(code):
        a = m.start()
        # the line breaks of a `:= by` / `rfl` written over several lines are kept (line numbers)
        trials.append((["C300"], line_of(text, a), ":= by rfl  →  := rfl",
                       text[:a] + ":= rfl" + "\n" * text.count("\n", a, m.end()) + text[m.end():]))
    for m in RX_APPLY.finditer(code):
        kw = m.group(1)
        a = m.start(1)
        if not tactic_context_ok(code, a, m.end()):
            continue
        convs = ["C173", "C204", "C40"] if kw == "apply" else ["C173"]
        trials.append((convs, line_of(text, a), f"{kw}  →  exact",
                       text[:a] + "exact" + text[a + len(kw):]))
    for a, b in instance_binders(code):
        # drop the binder and one adjacent space so the header stays well formed
        b2 = b + 1 if b < len(text) and text[b] == " " else b
        trials.append((["C568"], line_of(text, a), f"remove {text[a:b]}", text[:a] + text[b2:]))
    # C248 (new, not from the study): drop one name from an `open` line; if the line is left empty,
    # blank it (line numbers stay the same). Lines with `in`, `hiding`, `renaming` or `(` are skipped.
    for m in RX_OPEN.finditer(code):
        head, rest = m.group(1), m.group(2)
        names = rest.split()
        if not names or {"in", "hiding", "renaming"} & set(names) or "(" in rest:
            continue
        for i, nm in enumerate(names):
            keep = names[:i] + names[i + 1:]
            new_line = f"{head} {' '.join(keep)}" if keep else ""
            trials.append((["C248"], line_of(text, m.start()), f"{head} … drop {nm}",
                           text[:m.start()] + new_line + text[m.end():]))
    trials += induction_to_cases(text, code, too_many)
    trials += ab_candidates(text, code, too_many)
    return trials


# `induction x …` / `induction' x …` as a tactic step; group 1 the keyword, group 2 the rest of the call.
RX_INDUCTION = re.compile(r"(?<![\w'.])(induction'?)(?![\w'])")
# One alternative of `induction … with`, at the start of its line: `| succ k ih =>` (also `| @succ …`).
RX_ALT = re.compile(r"^([ \t]*)\|[ \t]*(@?[\w.']+)((?:[ \t]+[\w'.]+)*)[ \t]*=>", re.M)
VARIANTS = 16   # most copies tried for one `induction` place


def induction_to_cases(text, code, too_many=None):
    """C235 (bin 1, new: the study marked it [elaboration]): "Prefer `cases` over `induction` when
    no induction hypothesis is needed". For each `induction` step, a copy with `cases` instead, and
    `generalizing …` removed (`cases` has no such option); `induction'` becomes `cases'`. Flag the
    place if a copy still compiles: then the proof never needed the induction hypotheses.
    `cases … with` rejects names it has no hypothesis for (`| succ k ih`: "Too many variable
    names"), and in `induction … with` the hypotheses' names come after the constructor's own
    arguments, so the copies drop the last 0, 1, 2, … names of each alternative (`| succ k ih` ->
    `| succ k`); every combination, at most VARIANTS copies (above that, the same number dropped in
    every alternative). Fewer names than arguments is allowed (the rest are unnamed). `cases'`
    accepts extra names, so `induction'` needs no dropping.
    Skipped: `induction … using r` (a custom induction principle such as `Finset.induction_on` has
    no `cases` counterpart). Limit: names given later by `case succ k ih =>` or `rename_i` are not
    dropped, so such a proof's copies fail (a miss)."""
    out, n_places = [], 0
    for kw, a, e, _ in tactic_steps(code, r"induction'?"):
        call = code[a:e]
        if re.search(r"(?<![\w'.])using(?![\w'])", call):
            continue
        n_places += 1
        if n_places > CAP:
            if too_many is not None:
                too_many["C235"] = n_places
            continue
        new_kw = "cases'" if kw == "induction'" else "cases"
        # `generalizing a b` up to `with` or the end of the call
        g = re.search(r"[ \t]+generalizing(?![\w'])[^\n]*?(?=[ \t]+with(?![\w'])|$)", call)
        new_call = new_kw + call[len(kw):g.start()] + call[g.end():] if g else new_kw + call[len(kw):]
        alts = []          # (start, end) of each alternative's names, and the names
        if kw == "induction" and re.search(r"(?<![\w'.])with[ \t]*$", call):
            ind = len(code[line_bounds(code, a)[0]:a]) - len(code[line_bounds(code, a)[0]:a].lstrip())
            i, alt_ind = e, None
            for m in RX_ALT.finditer(code, e):
                # the alternatives are the next lines, all at one indentation (at least the step's)
                gap = code[i:m.start()]
                if gap.strip() or (alt_ind is not None and len(m.group(1)) != alt_ind) or len(m.group(1)) < ind:
                    break
                alt_ind = len(m.group(1))
                alts.append((m.start(3), m.end(3), m.group(3).split()))
                # the alternative's body: its indented lines below
                j = m.end()
                while True:
                    nl = code.find("\n", j)
                    if nl < 0:
                        j = len(code)
                        break
                    nxt = code[nl + 1:code.find("\n", nl + 1) if code.find("\n", nl + 1) >= 0 else len(code)]
                    if nxt.strip() and len(nxt) - len(nxt.lstrip()) <= alt_ind:
                        j = nl + 1
                        break
                    j = nl + 1
                i = j
                if j >= len(code):
                    break
        # which names to drop: every combination of 0..len(names) per alternative, fewest first
        combos = [()]
        for _, _, names in alts:
            combos = [c + (k,) for c in combos for k in range(len(names) + 1)]
        if len(combos) > VARIANTS:
            top = max((len(n) for _, _, n in alts), default=0)
            combos = [tuple(min(k, len(n)) for _, _, n in alts) for k in range(top + 1)]
        combos.sort(key=sum)
        for combo in combos:
            new = text[:a] + new_call + text[e:]
            shift = len(new_call) - (e - a)
            # rewrite the alternatives from the last one up, so earlier offsets stay right
            for (s, t, names), k in reversed(list(zip(alts, combo))):
                if k:
                    kept = names[:len(names) - k]
                    new = new[:s + shift] + "".join(" " + n for n in kept) + new[t + shift:]
            dropped = [", ".join(n[len(n) - k:]) for (_, _, n), k in zip(alts, combo) if k]
            desc = f"{kw}  →  {new_kw}" + (f" (drop {'; '.join(dropped)})" if dropped else "")
            out.append((["C235"], line_of(text, a), desc, new))
    return out


# ---------------------------------------------------------------- [trial-edit] A/B programs

AUTO = r"(?:simp_all|simp|dsimp|norm_num|decide|aesop|ring_nf|ring|omega|linarith|nlinarith|" \
       r"positivity|field_simp|tauto|trivial|simpa)"


def blank_span(text, a, b):
    """Delete text[a:b] but keep its line breaks, so line numbers stay the same."""
    return text[:a] + "\n" * text.count("\n", a, b) + text[b:]


def call_end(code, a):
    """End of the tactic call that starts at `a` (`simp [a, b] at h`, `rw [h]`): the end of its
    line, or a later line while a bracket opened in it is still open (`rw [a,` / `b]`); earlier at
    a `;`, `<;>`, `|`, `<|>` or `,` outside brackets, or at a bracket closing one opened before
    it (`(by simp)`, `⟨by simp, …⟩`). Blanks before that point are not part of the call."""
    depth, i = 0, a
    while i < len(code):
        ch = code[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and (ch in "\n;,|" or code.startswith("<;>", i) or code.startswith("<|>", i)):
            break
        i += 1
    while i > a and code[i - 1] in " \t":
        i -= 1
    return i


RX_SEP_BEFORE = re.compile(r"(<;>|;)[ \t]*$")
RX_SEP_AFTER = re.compile(r"[ \t]*(<;>|;)[ \t]*")


def tactic_steps(code, words):
    """Every tactic step written with one of `words` (a regex) at a place where a tactic starts:
    the start of a line (after indentation and an optional `·`), or after `by`, `=>`, `<;>` or
    `;` on its line. Yields (word, start, end, where), `where` = "line", "bullet" or the
    separator before it ("by", "=>", "<;>", ";"); `end` is call_end's."""
    for m in re.finditer(r"(?<![\w'.])(" + words + r")(?![\w'])", code):
        a = m.start(1)
        ls, _ = line_bounds(code, a)
        before = code[ls:a]
        st = before.strip()
        if not st:
            where = "line"
        elif st == "·":
            where = "bullet"
        elif re.search(r"(?<![\w'.])by$", st):
            where = "by"
        elif st.endswith(("=>", "<;>", ";")):
            where = next(s for s in ("=>", "<;>", ";") if st.endswith(s))
        else:
            continue
        yield m.group(1), a, call_end(code, a), where


# A declaration with every `@[...]` block above or before it (on its own lines or the keyword's
# line) and its modifiers; group 1 = the attribute blocks, group 2 = the keyword.
RX_DECL_ATTRS = re.compile(r"^((?:@\[[^\]]*\]\s*)*)(?:(?:private|protected|noncomputable|nonrec|"
                           r"unsafe|partial|public|meta)[ \t]+)*(theorem|lemma|def|instance|abbrev)\b",
                           re.M)


def simp_attr(attrs):
    """Does this attribute text (`@[simp, norm_cast]`, `attribute [simp] …`'s list) add `simp`?
    `simp` with options (`simp ←`, `simp 1100`, `scoped simp`) counts, and so does
    `to_additive (attr := simp)`; `local simp` (one section's helper) and `-simp` (removal) do
    not, nor `simps` (another attribute)."""
    for block in re.findall(r"\[([^\]]*)\]", attrs):
        for entry in re.split(r",(?![^()]*\))", block):
            e = entry.strip()
            if re.match(r"(?:scoped[ \t]+)?simp(?![\w'])", e) \
                    or re.search(r"\battr[ \t]*:=[^)]*(?<![\w'.-])simp(?![\w'])", e):
                return True
    return False


def decl_spans(code, text):
    """Every declaration: (start incl. attributes, keyword start, keyword, proof `:=` offset or
    None, end, attribute text)."""
    out = []
    for m in RX_DECL_ATTRS.finditer(code):
        he = header_end(code, m.end())
        end = decl_body_end(code, he, text) if he < len(code) else len(code)
        ps = next((i for i in range(he, end - 1) if code.startswith(":=", i)
                   and bracket_depth(code, he, i) == 0), None)
        out.append((m.start(), m.start(2), m.group(2), ps, end, m.group(1)))
    return out


def bracket_depth(code, a, b):
    """Brackets opened and not closed in code[a:b]."""
    seg = code[a:b]
    return sum(seg.count(c) for c in "([{⟨⦃") - sum(seg.count(c) for c in ")]}⟩⦄")


def decl_is_simp(spans, pos):
    """Is the declaration holding offset `pos` tagged `@[simp]` (see simp_attr)?"""
    return any(s <= pos < e and simp_attr(attrs) for s, _, _, _, e, attrs in spans)


def decl_body_end(code, a, text=None):
    """End of the declaration whose proof starts at `a`: the next line that starts at column 0.
    With `text`, a docstring or comment at column 0 (blank in `code`) also ends it, so an edit of
    this body never touches the next declaration's docstring."""
    m = re.compile(r"\n(?=\S)").search(code, a)
    end = m.start() + 1 if m else len(code)
    if text is not None:
        t = re.compile(r"\n(?=\S)").search(text, a)
        end = min(end, t.start() + 1 if t else len(text))
    return end


def body_start(code, decl_m):
    """(offset, ":=" or "where") of the top-level `:=` or `where` after the statement of the
    declaration matched by `decl_m`, or (None, None)."""
    i, depth = header_end(code, decl_m.end()), 0
    while i < len(code) - 1:
        ch = code[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif depth == 0 and code.startswith(":=", i):
            return i, ":="
        elif depth == 0 and re.match(r"where\b", code[i:i + 6]) and code[i - 1] in " \t\n":
            return i, "where"
        i += 1
    return None, None


def proof_start(code, decl_m):
    """Offset of the top-level `:=` after the statement of the declaration matched by `decl_m`;
    None for a declaration given by `where` fields (`instance : C α where …`): the `:=` there
    belongs to a field, not to the declaration."""
    i, kind = body_start(code, decl_m)
    return i if kind == ":=" else None


def noncomputable_sections(code):
    """(start, end) offsets of each `noncomputable section … end` (to the end of the file when it is
    not closed). Sections, namespaces and `mutual` blocks are matched with their `end`s."""
    out, stack = [], []
    for m in RX_SCOPE_OR_OPEN.finditer(code):
        if m.group(1) in ("namespace", "section", "mutual"):
            stack.append((m.start(), m.group(1) == "section" and "noncomputable" in m.group(0)))
        elif m.group(1) == "end" and stack:
            a, nc = stack.pop()
            if nc:
                out.append((a, m.end()))
    out += [(a, len(code)) for a, nc in stack if nc]
    return out


def ab_candidates(text, code, too_many=None):
    """Only the first CAP places of each edit kind are tried. The conventions of a kind with more
    places are written to `too_many` ({convention: number of places}), so their slots can say they
    were not fully checked."""
    out = []
    kinds = {}

    def add(convs, a, desc, new_text):
        k = desc.split(" ")[0] + "/" + convs[0]
        kinds[k] = kinds.get(k, 0) + 1
        if kinds[k] <= CAP:
            out.append((convs, line_of(text, a), desc, new_text))
        elif too_many is not None:
            for c in convs:
                too_many[c] = max(too_many.get(c, 0), kinds[k])

    spans = decl_spans(code, text)

    # whole proof -> rfl (C130, C544; C96 if @[simp], on its line or the lines above: simp_attr)
    for m in RX_DECL.finditer(code):
        if m.group(1) not in ("theorem", "lemma"):
            continue
        ps, kind = body_start(code, m)              # a proof by `where` fields is replaced whole
        if ps is None:
            continue
        pe = decl_body_end(code, ps, text)
        body = code[ps + len(kind):pe].strip()
        if " ".join(body.split()) in ("rfl", "by rfl"):     # also `by` / `rfl` on two lines
            continue
        convs = ["C130", "C544"] + (["C96"] if decl_is_simp(spans, m.start(1)) else [])
        new = text[:ps] + ":= rfl" + "\n" * text.count("\n", ps, pe) + text[pe:]
        add(convs, m.start(), "proof → rfl", new)

    # instance body -> inferInstance (C218); `where` fields count as the body
    for m in RX_DECL.finditer(code):
        if m.group(1) != "instance":
            continue
        ps, _ = body_start(code, m)
        if ps is None or "inferInstance" in code[ps:decl_body_end(code, ps)]:
            continue
        pe = decl_body_end(code, ps, text)
        add(["C218"], m.start(), "instance body → inferInstance",
            text[:ps] + ":= inferInstance" + "\n" * text.count("\n", ps, pe) + text[pe:])

    def branch_goes_on(ls, le):
        """Is the next code line after offset `le` indented deeper than the line starting at `ls`?
        (Then a bullet whose tactic is deleted still has a block: Lean accepts `·` alone on a
        line followed by the branch's lines.)"""
        nxt = re.match(r"\n(?:[ \t]*\n)*([ \t]*)\S", code[le:])
        ind = re.match(r"[ \t]*", code[ls:]).group(0)
        return bool(nxt) and len(nxt.group(1)) > len(ind)

    def delete_step(tac, a, e, where, convs):
        """Trials deleting one simp/dsimp/rw step code[a:e] (C133 and `convs`). A step alone on its
        line (after its indentation): the line, and every further line of a step written over
        several lines, is blanked; on a bullet line (`· simp`), the `·` stays when the branch goes
        on below (as A4 did for C163). A step with another tactic on its line
        (`simp; ring`, `constructor <;> simp`): the step and the separator next to it."""
        ls, _ = line_bounds(code, a)
        _, le = line_bounds(code, e)
        if where == "line":
            add(convs, a, f"delete {tac}", blank_span(text, ls, le))
        elif where == "bullet" and branch_goes_on(ls, le):
            add(convs, a, f"delete {tac}", text[:a] + "\n" * text.count("\n", a, le) + text[le:])
        if where in ("line", "bullet") and e == le:
            return                                   # nothing else on its line: done above
        sep = RX_SEP_AFTER.match(code, e)
        if sep and code[sep.end():sep.end() + 1] not in ("", "\n"):
            add(["C133"], a, f"delete {tac}", blank_span(text, a, sep.end()))
        elif where in ("<;>", ";"):
            b = RX_SEP_BEFORE.search(code, ls, a)
            if b:
                add(["C133"], a, f"delete {tac}", blank_span(text, b.start(), e))

    for tac, a, e, where in tactic_steps(code, AUTO):
        ls, _ = line_bounds(code, a)
        _, le = line_bounds(code, e)
        line_step = where in ("line", "bullet")
        if not line_step and not tactic_context_ok(code, a, e):
            continue
        # automation step closing a goal -> rfl (C219; C137 if it is a simp). At the start of a
        # line, everything after it on the line goes too (as before); elsewhere, the call only.
        stop = le if line_step else e
        if " at " not in code[a:stop] \
                and not (where == "=>" and tac in ("decide", "trivial")):   # also terms
            # C137: not in declarations tagged @[simp] (B: "in declarations not tagged @[simp]";
            # the convention: "unless you are intentionally proving a simp lemma"); not simpa
            convs = ["C219"] + (["C137"] if tac.startswith("simp") and tac != "simpa"
                                and not decl_is_simp(spans, a) else [])
            add(convs, a, f"{tac} → rfl",
                text[:a] + "rfl" + "\n" * text.count("\n", a, stop) + text[stop:])
        # delete a simp/dsimp step (C133; C163 if `simp … at` after a by_cases)
        if tac in ("simp", "dsimp"):
            rest = code[a:le]
            c163 = line_step and " at " in rest and "by_cases" in code[max(0, a - 1500):a]
            delete_step(tac, a, e, where, ["C133"] + (["C163"] if c163 else []))
    for tac, a, e, where in tactic_steps(code, r"rw|rewrite|simp_rw"):
        if where in ("line", "bullet") or tactic_context_ok(code, a, e):
            delete_step(tac, a, e, where, ["C133"])

    # simp only [h] -> rw [h] (C139)
    for m in re.finditer(r"\bsimp only \[([^\],\n]+)\]", code):
        add(["C139"], m.start(), "simp only [h] → rw [h]",
            text[:m.start()] + f"rw [{text[m.start(1):m.end(1)]}]" + text[m.end():])
    # simpa using h -> exact h (C181)
    for m in re.finditer(r"\bsimpa using ", code):
        add(["C181"], m.start(), "simpa using → exact",
            text[:m.start()] + "exact " + text[m.end():])
    # drop one lemma from a grind/apply_rules list (C169)
    for m in re.finditer(r"\b(grind|apply_rules)[ \t]*\[([^\]\n]*)\]", code):
        items = [x.strip() for x in text[m.start(2):m.end(2)].split(",") if x.strip()]
        for i, it in enumerate(items):
            keep = ", ".join(items[:i] + items[i + 1:])
            add(["C169"], m.start(), f"{m.group(1)} … drop {it}",
                text[:m.start(2)] + keep + text[m.end(2):])
    # one-line `have h : <property> := proof` -> fun_prop / positivity (C200, C217)
    rx_have = re.compile(r"^([ \t]*)(?:·[ \t]+)?have[ \t]+[\w']*[ \t]*:[ \t]*([^\n]*?)[ \t]*:=[ \t]*([^\n]+)$", re.M)
    for m in rx_have.finditer(code):
        ind, typ, prf = len(m.group(1)), m.group(2), m.group(3)
        nxt = re.match(r"\n([ \t]*)\S", code[m.end():])
        if nxt and len(nxt.group(1)) > ind:      # proof continues on the next line: skip
            continue
        a, b = m.start(3), m.end(3)
        if re.match(r"(Continuous|ContinuousOn|ContinuousAt|Differentiable|DifferentiableAt|"
                    r"DifferentiableOn|Measurable|AEMeasurable|ContDiff|ContDiffOn|ContDiffAt)\b", typ) \
                and "fun_prop" not in prf:
            add(["C200"], a, "proof → by fun_prop", text[:a] + "by fun_prop" + text[b:])
        if re.match(r"0[ \t]*(<|≤)", typ) and "positivity" not in prf:   # C217: `0 ≤ _`, `0 < _` only
            add(["C217"], a, "proof → by positivity", text[:a] + "by positivity" + text[b:])
    # drop a namespace qualifier X. (C261)
    for m in RX_QUALIFIER.finditer(code):
        ln_start = code.rfind("\n", 0, m.start()) + 1
        if RX_QUALIFIER_SKIP.match(code[ln_start:m.start()] + " "):
            continue
        add(["C261"], m.start(), f"drop {m.group(1)}.", text[:m.start()] + text[m.end():])
    # drop _root_. / nonrec (C279)
    for m in re.finditer(r"_root_\.|\bnonrec[ \t]+", code):
        add(["C279"], m.start(), f"drop {m.group(0).strip()}", text[:m.start()] + text[m.end():])
    # drop noncomputable on a declaration (C282, C664) and meta (C495). Not inside a
    # `noncomputable section`: there the edit compiles anyway, so it would say nothing.
    in_nc = noncomputable_sections(code)
    for m in re.finditer(r"\bnoncomputable[ \t]+(?=(?:private[ \t]+|protected[ \t]+)*(?:def|instance|abbrev)\b)", code):
        if any(a <= m.start() < b for a, b in in_nc):
            continue
        add(["C282", "C664"], m.start(), "drop noncomputable", text[:m.start()] + text[m.end():])
    for m in re.finditer(r"\bmeta[ \t]+(?=(?:def|instance|abbrev|theorem|lemma)\b)", code):
        add(["C495"], m.start(), "drop meta", text[:m.start()] + text[m.end():])
    # a `meta section` (named or not; also `public meta section`) -> `section`: if the file still
    # compiles, no declaration inside it needs `meta` (C495 B). Flagged at the
    # `meta section` line.
    for m in re.finditer(r"(?m)^(?:[ \t]*(?:public|@\[[^\]\n]*\])[ \t]+)*(meta[ \t]+)section\b", code):
        add(["C495"], m.start(1), "drop meta (section)", text[:m.start(1)] + text[m.end(1):])
    # by exact t -> t (C302)
    for m in re.finditer(r"\bby[ \t]+exact[ \t]+", code):
        add(["C302"], m.start(), "by exact t → t", text[:m.start()] + text[m.end():])
    # delete one import (C447, C553, C656) / one whole open command (C452)
    for m in re.finditer(r"^(?:public[ \t]+)?import[ \t][^\n]*$", code, re.M):
        add(["C447", "C553", "C656"], m.start(), "delete import", blank_span(text, m.start(), m.end()))
    for m in RX_OPEN.finditer(code):
        if " in" not in " " + m.group(2) + " ":
            add(["C452"], m.start(), "delete open", blank_span(text, m.start(), m.end()))
    # [Fintype α] -> [Finite α] (C525)
    for m in re.finditer(r"\[Fintype[ \t]", code):
        add(["C525"], m.start(), "Fintype → Finite", text[:m.start()] + "[Finite " + text[m.end():])
    # conv ... => rw [h]  ->  rw [h]   (C223; one-line conv whose only step is a rw)
    for m in re.finditer(r"\bconv(?:_lhs|_rhs)?\b[^\n]*?=>[ \t]*(rw[ \t]*\[[^\]\n]*\])[ \t]*$", code, re.M):
        add(["C223"], m.start(), "conv … => rw → rw",
            text[:m.start()] + text[m.start(1):m.end(1)] + text[m.end():])
    # @f _ _ x  ->  f x   (C269; drops `@` and the `_` arguments, which stand for implicits)
    for m in re.finditer(r"@([\w.'₀-₉]+)((?:[ \t]+(?:_|\([^()\n]*\)|[\w.'₀-₉]+))+)", code):
        args = re.findall(r"_|\([^()\n]*\)|[\w.'₀-₉]+", text[m.start(2):m.end(2)])
        if "_" not in args:
            continue
        kept = " ".join(a for a in args if a != "_")
        add(["C269"], m.start(), "drop @ and _ args",
            text[:m.start()] + text[m.start(1):m.end(1)] + (" " + kept if kept else "") + text[m.end():])
    # delete an instance and `#synth` its type in its place (C567, C710).
    # Only instances whose header has no binders (#synth needs a closed type).
    for d in RX_DECL.finditer(code):
        if d.group(1) != "instance":
            continue
        he = header_end(code, d.end())
        if he >= len(code) or code[he] != ":" or re.search(r"[\[({⦃]", code[d.end():he]):
            continue
        ps = proof_start(code, d)
        stop = ps if ps is not None else code.find("where", he)
        if stop is None or stop < 0:
            continue
        typ = " ".join(text[he + 1:stop].split())
        pe = decl_body_end(code, he, text)
        start = code.rfind("\n", 0, d.start()) + 1
        # `#synth` goes where the instance was (same namespace and section), on its first line;
        # the instance's other lines are blanked, so line numbers stay the same.
        nl = text.count("\n", start, pe)
        new_text = text[:start] + f"#synth {typ}" + "\n" * nl + text[pe:]
        add(["C567", "C710"], d.start(), "delete instance, #synth its type", new_text)

    # Measurable -> AEMeasurable in a declaration's hypotheses (C613). `AEMeasurable f μ` takes the
    # measure (default `volume`), so besides `AEMeasurable f` the trial also writes each measure
    # the declaration's header names, `AEMeasurable f μ`: a measure is a name the
    # file declares `(μ : Measure …)` (also `{μ ν : Measure …}`, in a `variable` line too) that
    # occurs in this declaration's header or statement.
    measures = set()
    for m in re.finditer(r"[({]([^:(){}\[\]]+?):[ \t]*(?:MeasureTheory\.)?Measure\b", code):
        measures.update(n for n in m.group(1).split() if re.fullmatch(r"[^\W\d][\w'₀-₉]*", n))
    for d in RX_DECL.finditer(code):
        he = header_end(code, d.end())
        ps = proof_start(code, d)
        head = code[d.end():ps if ps is not None and ps > he else he]
        mine = sorted(n for n in measures
                      if re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", head))
        for m in re.finditer(r"(?<![\w.])Measurable\b", code[d.end():he]):
            a = d.end() + m.start()
            add(["C613"], a, "Measurable → AEMeasurable", text[:a] + "AE" + text[a:])
            # the function: one name or one bracketed term right after `Measurable`
            f = re.match(r"[ \t]+(?:[\w.'₀-₉]+|\((?:[^()]|\([^()]*\))*\))", code[a + 10:he])
            if f:
                b = a + 10 + f.end()
                for mu in mine:
                    add(["C613"], a, f"Measurable → AEMeasurable … {mu}",
                        text[:a] + "AE" + text[a:b] + f" {mu}" + text[b:])

    for convs, a, desc, new_text in simp_without_it(text, code, spans):
        add(convs, a, desc, new_text)
    return out


# The tactic that asks `simp` to prove a statement: plain `simp`, or `simp [*]`, which also uses
# the statement's hypotheses (as Batteries' simpNF linter does for conditional lemmas).
SIMP_PROVES = "by intros; first | (simp; done) | simp [*]"
# `namespace`/`section`/`mutual`/`end` commands and `open` lines (an `open … in` applies to one
# command only and is not one of them)
RX_SCOPE_OR_OPEN = re.compile(r"(?m)^(?:(?:@\[[^\]\n]*\][ \t]*)*(?:(?:public|noncomputable|meta)"
                              r"[ \t]+)*(namespace|section|mutual|end)\b[ \t]*([^\s]*)|(open\b[^\n]*))")


def scope_at(code, pos):
    """(namespace, `open` lines) in effect at offset `pos` of the masked code."""
    stack = [([], [])]                  # per scope: (namespace parts it adds, its `open` lines)
    for m in RX_SCOPE_OR_OPEN.finditer(code, 0, pos):
        if m.group(3):
            if not re.search(r"(?<![\w'.])in[ \t]*$", m.group(3)):
                stack[-1][1].append(m.group(3).strip())
        elif m.group(1) == "end":
            if len(stack) > 1:
                stack.pop()
        else:
            parts = m.group(2).split(".") if m.group(1) == "namespace" and m.group(2) else []
            stack.append((parts, []))
    return ".".join(p for parts, _ in stack for p in parts), [o for _, os in stack for o in os]


def simp_without_it(text, code, spans):
    """C101 (bin 1) and C157 (A and B), one check: "take
    away the lemma's @[simp], ask simp to prove the lemma's statement; if it can, flag the
    lemma." Shortcut lemmas Mathlib keeps on purpose (`xor_self`) are flagged too (as written).

    Each trial appends to the end of the file, where every simp lemma of the file exists (as for
    Batteries' simpNF linter, which runs on the finished file):
        namespace <the lemma's namespace>      (`section` when there is none)
        <the `open` lines in effect at the lemma>
        attribute [-simp] <lemma>
        example : type_of% @<lemma> := <SIMP_PROVES>
        end <namespace>
    The copy compiles iff simp, with every simp lemma but this one, proves the lemma's
    statement (`type_of% @foo`: the statement with all its hypotheses). Nothing before the end
    of the file changes. Which lemmas:
      - `@[simp] theorem/lemma foo …` (also `@[simp, …]`, `@[simp ←]`, `@[scoped simp]`,
        `to_additive (attr := simp)`; not `local simp`), named `_root_.<full name>`, flagged
        at the keyword's line;
      - each name of an `attribute [simp] foo bar` line (not `local`, not `… in`), named as
        written (the namespace and `open` lines make it mean what it meant there), flagged at
        the attribute's line."""
    out = []
    end = text if text.endswith("\n") else text + "\n"

    def trial(pos, ref, desc):
        ns, opens = scope_at(code, pos)
        block = ([f"namespace {ns}"] if ns else ["section"]) + opens + [
            f"attribute [-simp] {ref}", f"example : type_of% @{ref} := {SIMP_PROVES}",
            f"end {ns}" if ns else "end"]
        out.append((["C101", "C157"], pos, desc, end + "\n" + "\n".join(block) + "\n"))

    for s, kw_at, kw, ps, e, attrs in spans:
        if kw not in ("theorem", "lemma") or not simp_attr(attrs):
            continue
        name = re.match(r"[ \t]+([^\s(\[{⦃:]+)", code[kw_at + len(kw):])
        if not name:
            continue
        n = name.group(1).split(".{")[0]                    # `foo.{u}`: universe names dropped
        ns, _ = scope_at(code, kw_at)
        full = n[len("_root_."):] if n.startswith("_root_.") else (f"{ns}.{n}" if ns else n)
        trial(kw_at, f"_root_.{full}", "simp proves it without @[simp]")
    for m in re.finditer(r"(?m)^attribute[ \t]*(\[[^\]\n]*\])[ \t]*([^\n]*)$", code):
        names = m.group(2).split()
        if not simp_attr(m.group(1)) or "in" in names:
            continue
        for n in names:
            if re.fullmatch(r"[\w.'₀-₉«»!?]+", n):
                trial(m.start(), n, f"simp proves {n} without @[simp]")
    return out


RX_ERR_POS = re.compile(r":(\d+):\d+: error")


def compile_errors(repo, rel, text, timeout):
    """Compile `text` as if it were `rel` inside `repo`.
    Returns (ok, seconds, errors, timed_out); errors = [(line or None, first line of message)]."""
    src = repo / rel
    fd, tmp = tempfile.mkstemp(suffix=".lean", prefix=src.stem + "_trial_", dir=src.parent)
    os.close(fd)
    tmp = pathlib.Path(tmp)
    try:
        tmp.write_text(text)
        t0 = time.time()
        try:
            r = subprocess.run(["lake", "env", "lean", str(tmp)], cwd=repo, capture_output=True,
                               text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return False, time.time() - t0, [(None, "timeout")], True
        out = r.stdout + r.stderr
        errs = []
        for ln in out.splitlines():
            if ": error" in ln:
                m = RX_ERR_POS.search(ln)
                errs.append((int(m.group(1)) if m else None, ln[:300]))
        return r.returncode == 0 and not errs, time.time() - t0, errs, False
    finally:
        tmp.unlink(missing_ok=True)


TIMED_OUT = "timed out after"   # start of the error of a compile stopped by its time limit


def compile_text(repo, rel, text, timeout):
    """Compile `text` as if it were `rel` inside `repo`. Returns (ok, seconds, first error); a
    compile stopped by the time limit has the error "timed out after <timeout> s" (it decided
    nothing)."""
    ok, secs, errs, timed_out = compile_errors(repo, rel, text, timeout)
    if timed_out:
        return False, secs, f"{TIMED_OUT} {timeout} s"
    return ok, secs, (errs[0][1] if errs else "")


# ---------------------------------------------------------------- batching (speed only)

def edit_span(text, new_text):
    """The one region where `new_text` differs from `text`: (start, end in text, replacement)."""
    n = min(len(text), len(new_text))
    a = 0
    while a < n and text[a] == new_text[a]:
        a += 1
    s = 0
    while s < n - a and text[len(text) - 1 - s] == new_text[len(new_text) - 1 - s]:
        s += 1
    return a, len(text) - s, new_text[a:len(new_text) - s]


RX_NEXT_COMMAND = re.compile(r"\n(?=\S)")   # a line starting at column 0 in the REAL text


def command_start(text, pos):
    """Start of the command whose keyword is at `pos`, including the `/--` docstring and `@[...]`
    lines right above it: Lean reports errors in a declaration's header at the start of this
    whole command (the docstring), not at the keyword."""
    k = text.rfind("\n", 0, pos) + 1
    while k > 0:
        before = text[:k].rstrip()
        if before.endswith("-/"):
            d = before.rfind("/--")
            if d < 0 or "-/" in before[d:-2]:
                break
            k = text.rfind("\n", 0, d) + 1
        else:
            prev = text.rfind("\n", 0, len(before)) + 1
            if text[prev:len(before)].lstrip().startswith("@["):
                k = prev
            else:
                break
    return k


def theorem_proofs(text):
    """Every theorem/lemma with a `:=` proof: (first line, last line, proof start, proof end).
    Lines run from the command start (docstring/attributes included) to the line before the next
    line that starts at column 0 in the real text (a docstring or comment there ends the range,
    so an error in it falls outside every theorem and the batch is recompiled one by one)."""
    code, _ = mask_code(text)
    out = []
    for m in RX_DECL.finditer(code):
        if m.group(1) not in ("theorem", "lemma"):
            continue
        ps = proof_start(code, m)
        if ps is None:
            continue
        pe = decl_body_end(code, ps, text)
        nxt = RX_NEXT_COMMAND.search(text, ps)
        last = line_of(text, nxt.start()) if nxt else line_of(text, len(text))
        out.append((line_of(text, command_start(text, m.start())), last, ps, pe))
    return out


def plan_batches(text, trials):
    """Split trial indices into batches. A trial can share a batch only if its edit lies inside
    one theorem's proof, stays within that theorem's lines and keeps the line count; each batch
    has at most one edit per theorem.
    Returns (batches: list of [trial index], owner: trial index -> theorem index)."""
    proofs = theorem_proofs(text)
    owner, singles = {}, []
    for i, t in enumerate(trials):
        a, b, repl = edit_span(text, t[3])
        k = next((k for k, (l0, l1, ps, pe) in enumerate(proofs)
                  if ps <= a and b <= pe and l0 <= line_of(text, a) and line_of(text, b) <= l1), None)
        if k is None or repl.count("\n") != text.count("\n", a, b):
            singles.append(i)
        else:
            owner[i] = k
    per_thm = {}
    for i, k in owner.items():
        per_thm.setdefault(k, []).append(i)
    rounds = max((len(v) for v in per_thm.values()), default=0)
    batches = [[v[r] for v in per_thm.values() if len(v) > r] for r in range(rounds)]
    return [[i] for i in singles] + batches, owner, proofs


def apply_edits(text, trials, idxs):
    """Apply several non-overlapping edits (from the end backwards, so offsets stay valid)."""
    spans = sorted((edit_span(text, trials[i][3]) for i in idxs), reverse=True)
    for a, b, repl in spans:
        text = text[:a] + repl + text[b:]
    return text


def run_batch(repo, rel, text, trials, idxs, proofs, owner, timeout):
    """Compile one batch. Returns {trial index: (passed, secs, error)}, None to retry every trial
    singly, or ("split", idxs with a parse error): those are compiled alone and the rest of the
    batch is compiled together again."""
    if len(idxs) == 1:
        ok, s, e = compile_text(repo, rel, trials[idxs[0]][3], timeout)
        return {idxs[0]: (ok, s, e)}
    ok, secs, errs, timed_out = compile_errors(repo, rel, apply_edits(text, trials, idxs), timeout)
    if timed_out:
        print(f"  batch of {len(idxs)}: timeout, recompiling one by one", file=sys.stderr)
        return None
    res = {i: (True, secs, "") for i in idxs}
    parse = set()
    for line, msg in errs:
        hit = [i for i in idxs if line is not None
               and proofs[owner[i]][0] <= line <= proofs[owner[i]][1]]
        if not hit:                             # outside every edited theorem
            print(f"  batch of {len(idxs)}: error outside its theorems, recompiling one by one: "
                  f"{msg.split(': error', 1)[-1][:120]}", file=sys.stderr)
            return None
        if "unexpected" in msg:                 # a parse error may also hide later theorems
            parse.update(hit)
    if parse:
        print(f"  batch of {len(idxs)}: parse error in {len(parse)} edit(s); those alone, "
              f"the other {len(idxs) - len(parse)} together again", file=sys.stderr)
        return ("split", sorted(parse))
    for line, msg in errs:
        hit = [i for i in idxs if line is not None
               and proofs[owner[i]][0] <= line <= proofs[owner[i]][1]]
        for i in hit:
            if res[i][0]:
                res[i] = (False, secs, msg)
    return res


# ---------------------------------------------------------------- one Lean process (speed only)

RUNNER = HERE / "lean" / "TrialRunner.lean"


def trial_manifest(text, trials, rel, base_path, tmp, threads):
    """Write each trial's edited text to the folder `tmp` and return the manifest that
    lean/TrialRunner.lean reads. `start` is the offset of the first character the edit changes,
    counted in UTF-8 bytes (as Lean counts positions), not in characters."""
    items = []
    for i, t in enumerate(trials):
        p = pathlib.Path(tmp) / f"{i}.lean"
        p.write_text(t[3], encoding="utf-8")
        a, _, _ = edit_span(text, t[3])
        items.append({"i": i, "path": str(p), "start": len(text[:a].encode("utf-8"))})
    return {"file": rel, "base": str(base_path), "threads": threads, "trials": items}


def run_snapshots(repo, rel, text, trials, threads, timeout):
    """Check every trial in one Lean process (lean/TrialRunner.lean). Returns
    (baseline, {trial index: (passed, secs, error)}, [trial indices it did not decide]),
    or None if the runner itself failed or timed out."""
    with tempfile.TemporaryDirectory(prefix="trial-edits-") as tmp:
        manifest = pathlib.Path(tmp) / "manifest.json"
        manifest.write_text(json.dumps(trial_manifest(text, trials, rel, repo / rel, tmp, threads)))
        try:
            r = subprocess.run(["lake", "env", "lean", "--run", str(RUNNER), str(manifest)],
                               cwd=repo, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            print("  trial runner: timeout", file=sys.stderr)
            return None
    lines = []
    for ln in r.stdout.splitlines():
        if ln.startswith("{"):
            try:
                lines.append(json.loads(ln))
            except ValueError:
                pass
    base = next((j for j in lines if j.get("baseline")), None)
    if r.returncode != 0 or base is None:
        print(f"  trial runner failed: {(r.stdout + r.stderr)[-300:]}", file=sys.stderr)
        return None
    outcome = {j["i"]: (j["ok"], j["ms"] / 1000, j["error"][:300])
               for j in lines if "ok" in j and "baseline" not in j}
    undecided = sorted(set(range(len(trials))) - set(outcome))
    return base, outcome, undecided


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("repo")
    ap.add_argument("file", help="path relative to the repo")
    ap.add_argument("--out", default="")
    ap.add_argument("--engine", choices=["snapshot", "cli"], default="snapshot",
                    help="snapshot: all trials in one Lean process (lean/TrialRunner.lean); "
                         "cli: one `lake env lean` per compile, with batching (the old way)")
    ap.add_argument("--jobs", type=int, default=0,
                    help="trials checked at once (default: half the CPUs for snapshot, 3 for cli)")
    ap.add_argument("--timeout", type=int, default=600,
                    help="seconds for one cli compile; the snapshot runner gets 3 times this in all")
    ap.add_argument("--no-batch", action="store_true",
                    help="cli engine: compile every trial alone (for checking the other modes)")
    a = ap.parse_args()
    repo = pathlib.Path(a.repo).resolve()
    rel = a.file
    text = (repo / rel).read_text()
    too_many = {}                       # convention -> places, when more than CAP of one kind
    trials = candidates(text, too_many)

    # snapshot engine first; anything it cannot do (it failed, or its baseline has an error, or an
    # edit touches the imports) goes to the cli engine below
    snap = None
    if a.engine == "snapshot" and not a.no_batch:
        threads = a.jobs or max(1, (os.cpu_count() or 2) // 2)
        print(f"{len(trials)} trials in one Lean process, {threads} at once", file=sys.stderr)
        t0 = time.time()
        snap = run_snapshots(repo, rel, text, trials, threads, 3 * a.timeout)
        if snap and not snap[0]["ok"]:
            snap = None
        if snap is None:
            print("  using the cli engine instead", file=sys.stderr)
        else:
            print(f"  done in {time.time() - t0:.0f}s; {len(snap[2])} trials left for the cli "
                  "engine", file=sys.stderr)
    if snap:
        ok, secs, err = True, snap[0]["ms"] / 1000, ""
    else:
        ok, secs, err = compile_text(repo, rel, text, a.timeout)
    print(f"baseline compile: {'ok' if ok else 'FAILED'} ({secs:.0f}s) {err}", file=sys.stderr)
    result = {"file": rel, "engine": "snapshot" if snap else "cli",
              "baseline_ok": ok, "baseline_secs": round(secs, 1), "baseline_error": err,
              "conventions": {c: {"title": t, "sides": SIDES[c], "flagged": [],
                                  **({"too_many": {"places": too_many[c], "tried": CAP}}
                                     if c in too_many else {})}
                              for c, t in TITLES.items()},
              "trials": []}
    if ok:
        outcome, size, compiles = {}, {}, 0
        if snap:
            outcome = dict(snap[1])
            size = {i: 1 for i in outcome}
            batches, owner, proofs = [[i] for i in snap[2]], {}, []
        elif a.no_batch:
            batches, owner, proofs = [[i] for i in range(len(trials))], {}, []
        else:
            batches, owner, proofs = plan_batches(text, trials)
        print(f"{sum(map(len, batches))} trials in {len(batches)} compiles", file=sys.stderr)
        pending = batches
        with cf.ThreadPoolExecutor(a.jobs or 3) as pool:
            # rounds: a batch that cannot be decided comes back as single trials, or (parse error)
            # as its parse-error trials alone plus the rest as a smaller batch; singles always decide
            while pending:
                futs = {pool.submit(run_batch, repo, rel, text, trials, b, proofs, owner, a.timeout): b
                        for b in pending}
                compiles += len(pending)
                pending = []
                for f in cf.as_completed(futs):
                    b, r = futs[f], f.result()
                    if r is None:
                        pending += [[i] for i in b]
                    elif isinstance(r, tuple):
                        pending += [[i] for i in r[1]]
                        rest = [i for i in b if i not in r[1]]
                        if rest:
                            pending.append(rest)
                    else:
                        outcome.update(r)
                        size.update({i: len(b) for i in r})
        print(f"{compiles} compiles in total", file=sys.stderr)
        result["compiles"] = compiles
        for i in sorted(outcome):
            convs, line, desc, _ = trials[i]
            passed, s, e = outcome[i]
            late = not passed and e.startswith(TIMED_OUT)     # undecided, not "fails"
            result["trials"].append({"conventions": convs, "line": line, "edit": desc,
                                     "still_compiles": passed, "secs": round(s, 1), "error": e,
                                     "batch_size": size[i], **({"timed_out": True} if late else {})})
            print(f"  line {line:4} {desc:40} "
                  f"{'COMPILES -> flag' if passed else 'TIMED OUT' if late else 'fails'}",
                  file=sys.stderr)
            if passed:
                for c in convs:
                    result["conventions"][c]["flagged"].append({"line": line, "edit": desc})
            if late:
                for c in convs:
                    result["conventions"][c].setdefault("timed_out", []).append(
                        {"line": line, "edit": desc})
        result["trials"].sort(key=lambda t: t["line"])
        for c in result["conventions"].values():
            c["flagged"].sort(key=lambda x: x["line"])
    js = json.dumps(result, indent=2, ensure_ascii=False)
    if a.out:
        pathlib.Path(a.out).write_text(js)
    else:
        print(js)
    sys.exit(0 if ok else 2)


if __name__ == "__main__":
    main()
