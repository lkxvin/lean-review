#!/usr/bin/env python3
"""Make the test cases C<id>/good_<level> and C<id>/bad_<level> from the table CASES below.

Each row is one Mathlib excerpt (file, first and last line) and one edit. good_1 is the excerpt
exactly as in Mathlib; bad_1 is the same excerpt with the edit. The edit is checked with Lean: the
whole Mathlib file with the edit must compile (`lake env lean`, run in lean-project/), so bad_1 is
working code that only breaks the convention.

An edit replaces the first `from` on Mathlib line `line` by `to`. `to` may contain new lines (the
edit adds lines); `from` = "" inserts `to` at the start of the line; a blank line with
`from` = "\n", `to` = "" is deleted.

A row may give `untested_sides`, {side: reason}, for a bin C side that no Mathlib excerpt can test
(e.g. C196 B: `induction'` exists only under `import Mathlib.Tactic`); run_tests.py then reports that
side "not tested" with the reason instead of grading it.

A row may give `level` (1 easy, 2 trickier, 3 trickiest; default 1): its cases are good_<level> and
bad_<level>. A convention has at most one row per level.

`expected` lists the planted violation's lines in bad_1/test.lean as [first, last]; [0, 0] means the
whole file (programs that judge a file, not a line).

Rows with `lean=True` are for programs that need Lean (they elaborate test.lean). There test.lean
must compile on its own, so it is the Mathlib file from line 1 to the end of the excerpt (line
numbers are Mathlib's), and the compile check is test.lean itself, good and bad. Only flags on the
excerpt's lines (`graded_lines`) are graded: the lines above it are Mathlib context.

Level 2 rows for bins A and B give two more keys:
- `excerpt`: where bad_2's violation is planted, chosen in this order: "level 1" (the level 1
  excerpt, when the trickier form fits and compiles there), else "same file" (a longer excerpt of
  the level 1 file), else "other file"; `excerpt_why` says why the earlier choices did not work.
  all_cases() checks the choice against the level 1 row.
- `good`: good_2's own excerpt, unchanged Mathlib with a near miss (code that looks like the
  violation but is not one): {"file", "lines", "near_miss_line" (Mathlib line), "near_miss"
  (what it is)}; or {"none": reason} when no near miss was found (then there is no good_2).
Rows without `good` make good_<level> from the bad case's excerpt, unedited (as at level 1).

More rows are in rows/*.json, the same keys. Rows for bin A and bin B conventions (study bins 2
and 3) are all `lean=True` (their programs are run as a review runs them, which needs test.lean to
compile); bin 1 rows there may be text rows.

Usage (from lean-review/): python3 tests/programs/excerpts/make_cases.py [C116 ...] [--level=2] [--no-compile]
(--level=N: only the rows of that level; the other levels' cases are left as they are)
"""
import concurrent.futures
import contextlib
import fcntl
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
LEAN_REVIEW = HERE.parents[2]                  # lean-review/
PROJECT = pathlib.Path(os.environ.get("LEAN_PROJECT", LEAN_REVIEW.parent / "lean-project"))
MATHLIB = PROJECT / ".lake/packages/mathlib"
COMMIT = "79d0395a1825a6264ad5d269e35e60537518955e"   # lean-project/lake-manifest.json

CASES = [
    dict(conv="C68", file="Mathlib/Order/Bounded.lean", lines=[259, 264],
         line=263, frm="", to="\n", expected=[[5, 5]]),
    dict(conv="C105", file="Mathlib/Logic/Denumerable.lean", lines=[58, 59],
         line=59, frm="simpa using h", to="simp at h\n  exact h", expected=[[2, 3]]),
    dict(conv="C107", file="Mathlib/Order/Basic.lean", lines=[121, 122], lean=True,
         line=121, frm="@[simp]", to="@[simp, nolint simpNF]", expected=[[121, 121]]),
    dict(conv="C116", file="Mathlib/Algebra/Group/Basic.lean", lines=[115, 117],
         line=117, frm="rw [", to="erw [", expected=[[3, 3]]),
    dict(conv="C126", file="Mathlib/Order/SupIndep.lean", lines=[385, 389],
         line=388, frm="at h ⊢", to="at *", expected=[[4, 4]]),
    dict(conv="C177", file="Mathlib/Data/Nat/Basic.lean", lines=[60, 61],
         line=61, frm="rw [Nat.div_div_eq_div_mul, ", to="rw [Nat.div_div_eq_div_mul]\n  rw [",
         expected=[[2, 3]]),
    dict(conv="C183", file="Mathlib/Data/Nat/Multiplicity.lean", lines=[131, 135],
         line=134, frm="have h0", to="let h0", expected=[[4, 4]]),
    dict(conv="C190", file="Mathlib/Order/Bounded.lean", lines=[259, 264],
         line=262, frm="rintro ⟨b, hb⟩", to="intro h\n  rcases h with ⟨b, hb⟩", expected=[[4, 5]]),
    dict(conv="C199", file="Mathlib/Data/Nat/Basic.lean", lines=[67, 68],
         line=68, frm="simp [", to="simp? [", expected=[[2, 2]]),
    dict(conv="C222", file="Mathlib/Data/Nat/ModEq.lean", lines=[581, 583],
         line=583, frm="by decide", to="by native_decide", expected=[[3, 3]]),
    dict(conv="C259", file="Mathlib/Order/Basic.lean", lines=[269, 270],
         line=270, frm="fun h' ↦", to="fun h' =>", expected=[[2, 2]]),
    dict(conv="C264", file="Mathlib/Order/Basic.lean", lines=[237, 239],
         line=238, frm="a ≠ b :=", to="a ≠ b\n    :=", expected=[[3, 3]]),
    dict(conv="C281", file="Mathlib/Data/Nat/Basic.lean", lines=[67, 71],
         line=69, frm="\n", to="", expected=[[2, 3]]),
    dict(conv="C292", file="Mathlib/Order/Basic.lean", lines=[272, 273],
         line=273, frm="<|", to="$", expected=[[2, 2]]),
    dict(conv="C298", file="Mathlib/Order/Cover.lean", lines=[658, 664],
         line=664, frm="h.left j", to="h.1 j", expected=[[7, 7]]),
    dict(conv="C388", file="Mathlib/Data/Nat/Basic.lean", lines=[110, 113],
         line=110, frm="/-- ", to="/-! ", expected=[[1, 1]]),
    dict(conv="C614", file="Mathlib/Order/Defs/PartialOrder.lean", lines=[69, 70],
         line=70, frm="", to="@[trans]\n", expected=[[2, 2]]),
    dict(conv="C735", file="Mathlib/Data/Nat/Basic.lean", lines=[1, 20],
         line=10, frm="", to="public import Mathlib.Logic.Basic\n", expected=[[9, 10]]),
    dict(conv="C753", file="Mathlib/Data/Nat/Basic.lean", lines=[1, 20],
         line=13, frm="", to="open Function\n", expected=[[0, 0]]),
    # programs that need Lean (lean=True)
    dict(conv="C263", file="Mathlib/Data/Nat/ModEq.lean", lines=[581, 586], lean=True,
         line=583, frm="have help", to="let help", expected=[[583, 583]]),
    dict(conv="C770", file="Mathlib/Order/Restriction.lean", lines=[107, 108], lean=True,
         line=107, frm="(x : Π a, π a)", to="(x : ∀ a, π a)", expected=[[107, 107]]),    dict(conv="C598", file="Mathlib/Order/Extension/Linear.lean", lines=[92, 93], lean=True,
         line=93, frm="⟨(default : α)⟩", to="⟨match ‹Inhabited α› with | ⟨a⟩ => a⟩",
         expected=[[93, 93]]),    dict(conv="C609", file="Mathlib/Order/Defs/Unbundled.lean", lines=[62, 64], lean=True,
         line=64, frm="Std.Antisymm r", to="Std.Antisymm r, Std.Refl r", expected=[[64, 64]]),
    # programs that need the declaration export (also lean=True); they flag a declaration at its
    # first line (doc comment or attribute included), so the expected range is the declaration
    dict(conv="C299", file="Mathlib/Order/Basic.lean", lines=[579, 582], lean=True,
         line=581, frm=" : Prop :=", to=" :=", expected=[[579, 582]]),
    dict(conv="C328", file="Mathlib/Order/Basic.lean", lines=[614, 616], lean=True,
         line=615, frm="theorem le_update_iff", to="theorem le_update", expected=[[614, 616]]),
    dict(conv="C333", file="Mathlib/Logic/Function/Basic.lean", lines=[832, 834], lean=True,
         line=833, frm="def FactorsThrough", to="def factors_through", expected=[[832, 834]]),
    dict(conv="C345", file="Mathlib/Order/Basic.lean", lines=[455, 457], lean=True,
         line=456, frm="toPreorder_injective", to="toPreorder_inj", expected=[[455, 457]]),
    dict(conv="C369", file="Mathlib/Data/Nat/Basic.lean", lines=[70, 71], lean=True,
         line=70, frm="pow_right_injective", to="pow_right_injective_", expected=[[70, 71]]),
    dict(conv="C432", file="Mathlib/Logic/Function/Basic.lean", lines=[401, 402], lean=True,
         line=401, frm="theorem IsPartialInv.eq", to="def IsPartialInv.eq", expected=[[401, 402]]),
    dict(conv="C605", file="Mathlib/Order/Basic.lean", lines=[510, 511], lean=True,
         line=511, frm="⟨Not⟩", to="let c := Not\n  ⟨c⟩", expected=[[510, 512]]),
    dict(conv="C660", file="Mathlib/Logic/Function/Basic.lean", lines=[569, 572], lean=True,
         line=571, frm=" : α :=", to=" :=", expected=[[569, 572]]),
    # trial-edit programs (trial_edits.py; also lean=True): a flag is on the line of the edited place
    dict(conv="C173", file="Mathlib/Order/Defs/LinearOrder.lean", lines=[228, 232], lean=True,
         line=231, frm="exact compare_eq_iff_eq", to="refine compare_eq_iff_eq", expected=[[231, 231]]),
    dict(conv="C204", file="Mathlib/Order/Defs/LinearOrder.lean", lines=[234, 239], lean=True,
         line=237, frm="exact h1", to="apply h1", expected=[[237, 237]]),
    dict(conv="C300", file="Mathlib/Logic/Function/Defs.lean", lines=[41, 41], lean=True,
         line=41, frm=":= rfl", to=":= by rfl", expected=[[41, 41]]),
    dict(conv="C568", file="Mathlib/Logic/Unique.lean", lines=[178, 179], lean=True,
         line=178, frm="[Unique α]", to="[Unique α] [Nonempty α]", expected=[[178, 178]]),
    dict(conv="C235", file="Mathlib/Data/Nat/Basic.lean", lines=[146, 154], lean=True,
         line=148, frm="cases b with", to="induction b with", expected=[[148, 148]]),
    # level 2 (trickier): a good excerpt with a near miss where one exists, and the violation in a
    # less plain form
    dict(conv="C68", level=2, file="Mathlib/Order/WellFounded.lean", lines=[255, 262],
         line=261, frm="", to="  \n", expected=[[7, 7]]),
    dict(conv="C105", level=2, file="Mathlib/Order/Minimal.lean", lines=[356, 358],
         line=358, frm="simpa [Set.minimal_iff_forall_sdiff_singleton hP, hs] using h",
         to="simp [Set.minimal_iff_forall_sdiff_singleton hP,\n    hs] at h\n  exact h", expected=[[3, 5]]),
    dict(conv="C107", level=2, file="Mathlib/Logic/Function/Defs.lean", lines=[41, 43], lean=True,
         line=43, frm="f ∘' g = f ∘ g", to="id (f ∘' g) = f ∘ g", expected=[[43, 43]]),
    dict(conv="C126", level=2, file="Mathlib/Order/Irreducible.lean", lines=[98, 105],
         line=103, frm="at ih ⊢", to="at*", expected=[[6, 6]]),
    dict(conv="C177", level=2, file="Mathlib/Algebra/Group/Basic.lean", lines=[1009, 1024],
         line=1018, frm="rw [← one_mul (f a c), ← hf_swap pab, mul_assoc]",
         to="rw [← one_mul (f a c)]\n    -- then cancel with the swap identity\n    rw [← hf_swap pab, mul_assoc]",
         expected=[[10, 12]]),
    dict(conv="C190", level=2, file="Mathlib/Order/Cofinal.lean", lines=[154, 160],
         line=158, frm="rintro ⟨x, h⟩", to="intro hx; rcases hx with ⟨x, h⟩", expected=[[5, 5]]),
    dict(conv="C259", level=2, file="Mathlib/Order/KonigLemma.lean", lines=[82, 89],
         line=86, frm="fun i ↦ ?_⟩", to="fun i\n    => ?_⟩", expected=[[5, 6]]),
    dict(conv="C281", level=2, file="Mathlib/Order/Minimal.lean", lines=[353, 361],
         line=359, frm="", to="\n", expected=[[7, 9]]),
    # near miss: the outer `induction n` (line 57) uses `ihn`; the planted one is the inner step
    dict(conv="C235", level=2, file="Mathlib/Order/Iterate.lean", lines=[55, 65], lean=True,
         line=61, frm="cases n with", to="induction n with", expected=[[61, 61]]),
]


def all_cases():
    """CASES above, then the rows in rows/*.json."""
    bins = {f"C{c['id']}": c["bin"] for c in
            json.loads((LEAN_REVIEW / "study/conventions_sorted.json").read_text())}
    rows = list(CASES)
    for f in sorted((HERE / "rows").glob("*.json")):
        for c in json.loads(f.read_text(encoding="utf-8")):
            assert c.get("lean") or bins[c["conv"]] == 1, f"{f.name}: {c['conv']} must be lean=True"
            rows.append(c)
    keys = [(c["conv"], c.get("level", 1)) for c in rows]
    assert len(keys) == len(set(keys)), "a convention has two rows for one level"
    level1 = {c["conv"]: c for c in rows if c.get("level", 1) == 1}
    for c in rows:                   # the excerpt order of level 2 rows
        if "excerpt" not in c:
            continue
        one = level1[c["conv"]]
        same_file, same_lines = c["file"] == one["file"], c["lines"] == one["lines"]
        actual = ("level 1" if same_file and same_lines else "same file" if same_file
                  else "other file")
        assert c["excerpt"] == actual, f"{c['conv']}: excerpt says {c['excerpt']!r}, is {actual!r}"
        assert actual == "level 1" or c.get("excerpt_why"), f"{c['conv']}: excerpt_why missing"
    return rows


def apply_edit(lines, c):
    """lines: the Mathlib file as a list of lines (each ending in a newline)."""
    i = c["line"] - 1
    assert c["frm"] in lines[i], f"{c['conv']}: {c['frm']!r} not on line {c['line']}"
    return lines[:i] + [lines[i].replace(c["frm"], c["to"], 1)] + lines[i + 1:]


def locks():
    """The slot lock files. LEAN_SLOTS (default 3) sets how many; `run_tests.py --jobs N` sets it
    to N for its workers (speed only)."""
    n = max(1, int(os.environ.get("LEAN_SLOTS", "3")))
    return [pathlib.Path(tempfile.gettempdir()) / f"convention-tests-lean-{i}.lock" for i in range(n)]


@contextlib.contextmanager
def lean_slot():
    """Hold one of LEAN_SLOTS (default 3) slots for running Lean, shared by every process running
    these scripts, so that several runs at once do not exhaust the machine's memory (speed only)."""
    while True:
        for path in locks():
            f = open(path, "w")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                f.close()
                continue
            try:
                yield
            finally:
                f.close()
            return
        time.sleep(1)


def compiles(lines):
    """Does this Lean text compile? (exit code 0 and no error)"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write("".join(lines))
    with lean_slot():
        r = subprocess.run(["lake", "env", "lean", f.name], cwd=PROJECT, capture_output=True, text=True)
    pathlib.Path(f.name).unlink()
    ok = r.returncode == 0 and "error:" not in r.stdout
    return ok, (r.stdout + r.stderr).strip()


def texts(c):
    """(good_1 text, bad_1 text, what the compile check compiles) as lists of lines."""
    a, b = c["lines"]
    src = (MATHLIB / c["file"]).read_text(encoding="utf-8").splitlines(keepends=True)
    edited = apply_edit(src, c)      # the edited line stays one list item, so slices still match
    if c.get("lean"):
        return src[:b], edited[:b], [src[:b], edited[:b]]
    return src[a - 1:b], edited[a - 1:b], [edited]


def good_text(c):
    """good_<level>'s text when the row gives its own good excerpt (`good`), else None."""
    g = c.get("good")
    if not g or "none" in g:
        return None
    a, b = g["lines"]
    src = (MATHLIB / g["file"]).read_text(encoding="utf-8").splitlines(keepends=True)
    return src[:b] if c.get("lean") else src[a - 1:b]


def check(c):
    """Compile check: (all compile?, output of the first that does not)."""
    extra = [good_text(c)] if good_text(c) else []
    for lines in texts(c)[2] + extra:
        ok, out = compiles(lines)
        if not ok:
            return ok, out
    return True, ""


def describe(c):
    if c["frm"] == "\n" and c["to"] == "":
        return "deleted this blank line"
    if c["frm"] == "":
        return f"inserted {c['to']!r} before this line"
    return f"{c['frm']!r} -> {c['to']!r}"


def graded_good(c, a, b):
    """graded_lines (and untested_sides) of a good case with its own excerpt, lines a..b."""
    if not c.get("lean"):
        return {}
    return {"graded_lines": [a, b], **({"untested_sides": c["untested_sides"]}
                                       if "untested_sides" in c else {})}


def write_case(c, titles, edit_ok):
    a, b = c["lines"]
    good, bad, _ = texts(c)
    first = 1 if c.get("lean") else a           # Mathlib line of test.lean's line 1
    added = c["to"].count("\n") - c["frm"].count("\n")
    common = {"convention": c["conv"], "checking_for": titles[int(c["conv"][1:])], "level": c.get("level", 1),
              "source": {"mathlib_commit": COMMIT, "file": c["file"], "lines": [a, b]}}
    graded = lambda n: {"graded_lines": [a, n], **({"untested_sides": c["untested_sides"]}
                                                    if "untested_sides" in c else {})} if c.get("lean") else {}
    g = c.get("good")
    good_case = (f"good_{c.get('level', 1)}", good, common["source"],
                 {"label": "good", "key_line": c["line"] - first + 1, "changed": False, "edit": None,
                  **graded(b), "expected_flags": []})
    if g and "none" in g:            # no near miss found: no good case at this level
        good_case = None
    elif g:                          # the good case's own excerpt, with a near miss
        ga, gb = g["lines"]
        gfirst = 1 if c.get("lean") else ga
        good_case = (good_case[0], good_text(c),
                     {"mathlib_commit": COMMIT, "file": g["file"], "lines": [ga, gb]},
                     {"label": "good", "key_line": g["near_miss_line"] - gfirst + 1, "changed": False,
                      "edit": None, "near_miss": {"test_line": g["near_miss_line"] - gfirst + 1,
                                                  "mathlib_line": g["near_miss_line"],
                                                  "what": g["near_miss"]},
                      **graded_good(c, ga, gb), "expected_flags": []})
    excerpt = ({"excerpt": {"choice": c["excerpt"], **({"why": c["excerpt_why"]}
                                                       if c.get("excerpt_why") else {})}}
               if "excerpt" in c else {})
    bad_case = (f"bad_{c.get('level', 1)}", bad, common["source"],
                {"label": "bad", "key_line": c["line"] - first + 1, "changed": True,
                 "edit": {"test_line": c["line"] - first + 1, "mathlib_line": c["line"],
                          "what": describe(c), "from": c["frm"], "to": c["to"]},
                 **excerpt, "edit_compiles": edit_ok, **graded(b + added),
                 "expected_flags": [{"lines": s} for s in c["expected"]]})
    for name, text, source, extra in [x for x in (good_case, bad_case) if x]:
        d = HERE / c["conv"] / name
        d.mkdir(parents=True, exist_ok=True)
        (d / "test.lean").write_text("".join(text), encoding="utf-8")
        case = {"convention": common["convention"], "checking_for": common["checking_for"],
                "case": name, "level": common["level"], **extra, "source": source}
        (d / "case.json").write_text(json.dumps(case, indent=2, ensure_ascii=False) + "\n",
                                     encoding="utf-8")


def main():
    only = [x for x in sys.argv[1:] if x.startswith("C")]
    level = next((int(x.split("=")[1]) for x in sys.argv[1:] if x.startswith("--level=")), None)
    rows = [c for c in all_cases() if (not only or c["conv"] in only)
            and (level is None or c.get("level", 1) == level)]
    titles = {c["id"]: c["title"] for c in
              json.loads((LEAN_REVIEW / "study/conventions_sorted.json").read_text())}
    if "--no-compile" in sys.argv:
        results = [(None, "") for _ in rows]
    else:
        with concurrent.futures.ThreadPoolExecutor(4) as ex:
            results = list(ex.map(check, rows))
    for c, (ok, out) in zip(rows, results):
        write_case(c, titles, ok)
        status = "not checked" if ok is None else "compiles" if ok else "DOES NOT COMPILE"
        print(f"{c['conv']}: compile check {status}")
        if ok is False:
            print("   " + out[:600].replace("\n", "\n   "))


if __name__ == "__main__":
    main()
