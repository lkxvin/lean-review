"""Programs: for every convention's program (bin 1 `full`, A, B; bin C has A and B), made-up
examples with the lines it must flag: at least one where it flags (a bad example) and one where it
flags nothing (a good one). The examples are in program_examples.json.

Each example is run as a review runs the file (review_file.py), with Lean replaced by made-up Lean
output and everything else the review's own code:
  - the declaration export: the example's "decls" (made-up declarations; none if not given);
  - info_checks.py: its Lean call (info_facts) returns the example's "info_facts", and
    its `lake shake` call (shake) the example's "shake";
  - lean_linters.py: its Lean calls return the example's "linter_warnings" and "lint" (#lint);
  - trial_edits.py: a trial edit "still compiles" if its line is in "trials_compile";
  - then program_checks.py with all of them, for this one convention (--only), as a review runs it.
"flags" are the lines the slot must flag, exactly; "places" (optional) the exact (line, column)
places.
The reviewed file is "T.lean" unless the example gives a "file" path; "other_files" ({path: text})
are other files of the repo (the umbrella file of C496/C744, files C623 searches); "ext_types" is
the export's ext_types.tsv text (C494, C731).
No Lean, no AI."""
import contextlib
import io
import json
import pathlib
import tempfile
import unittest
from unittest import mock

import helpers  # noqa: F401  (sets the import paths)
import info_checks
import lean_linters
import program_checks as pc
import trial_edits
from export_decls import module_name

HERE = pathlib.Path(__file__).resolve().parent
_DATA = json.loads((HERE / "program_examples.json").read_text())
EXAMPLES = _DATA["examples"]
AI_ONLY = _DATA["ai_only"]    # slots with no program: the AI alone judges them


def _main(module, argv):
    with mock.patch("sys.argv", ["x", *argv]), contextlib.redirect_stderr(io.StringIO()), \
            contextlib.redirect_stdout(io.StringIO()):
        try:
            module.main()
        except SystemExit:
            pass


def run(cid, example):
    """{slot: {"status", "lines"}} of convention cid's programs on one example."""
    rel = example.get("file", "T.lean")
    module = module_name(rel)
    with tempfile.TemporaryDirectory() as tmp:
        root = pathlib.Path(tmp)
        for path, text in {**example.get("other_files", {}), rel: example.get("text", "-- a file\n")}.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text, encoding="utf-8")
        decls = root / ".work" / "decls.jsonl"
        decls.parent.mkdir()
        helpers.write_decls(decls, [helpers.decl(**{"module": module, **d}) for d in example.get("decls", [])])
        ext = []
        if "ext_types" in example:
            (root / ".work" / "ext_types.tsv").write_text(example["ext_types"], encoding="utf-8")
            ext = ["--ext-types", str(root / ".work" / "ext_types.tsv")]
        work = root / ".work"
        facts = example.get("info_facts", [])
        warns = [tuple(w) for w in example.get("linter_warnings", [])]
        lint = [tuple(x) for x in example.get("lint", [])]
        compiles = set(example.get("trials_compile", []))
        with mock.patch.object(info_checks, "info_facts",
                               lambda repo, rel, timeout: (facts, ["infofacts: 1 trees, 0 errors"])), \
                mock.patch.object(info_checks, "shake",
                                  lambda repo, rel, timeout: (0, example.get("shake", ""))):
            _main(info_checks, [str(root), rel, "--out", str(work / "info.json")])
        with mock.patch.object(lean_linters, "compile_warnings", lambda repo, rel, timeout: (warns, 0)), \
                mock.patch.object(lean_linters, "batteries_lint", lambda repo, module, timeout: (
                    lint, f"-- Found {len(lint)} errors in 1 declarations")):
            _main(lean_linters, [str(root), rel, "--module", module, "--out", str(work / "lint.json")])
        with mock.patch.object(trial_edits, "compile_text", lambda repo, rel, text, timeout: (True, 0.0, "")), \
                mock.patch.object(trial_edits, "run_batch",
                                  lambda repo, rel, text, trials, idxs, proofs, owner, timeout:
                                  {i: (trials[i][1] in compiles, 0.0, "") for i in idxs}):
            _main(trial_edits, [str(root), rel, "--engine", "cli", "--no-batch", "--jobs", "1",
                                "--out", str(work / "trial.json")])
        # the same inputs, in the same order, as review_file.program_inputs gives a review
        _main(pc, [str(root), rel, "--decls", str(decls), *ext, "--lint", str(work / "lint.json"),
                   "--lint", str(work / "info.json"), "--trial", str(work / "trial.json"),
                   "--only", cid, "--out", str(work / "out.json")])
        sides = json.loads((work / "out.json").read_text())["conventions"][cid]["sides"]
    return {s: {"status": r["status"], "lines": sorted({f["line"] for f in r["flagged"]}),
                "places": sorted({(f["line"], f.get("col", 0)) for f in r["flagged"]})}
            for s, r in sides.items()}


class TestPrograms(unittest.TestCase):
    def test_examples(self):
        for cid, slots in EXAMPLES.items():
            for slot, examples in slots.items():
                for i, ex in enumerate(examples):
                    with self.subTest(f"{cid} {slot} example {i + 1}"):
                        got = run(cid, ex)[slot]
                        self.assertIn(got["status"], ("pass", "flags"), got)
                        self.assertEqual(got["lines"], ex["flags"])
                        if "places" in ex:              # exact (line, column) places, when given
                            self.assertEqual(got["places"], sorted(map(tuple, ex["places"])))

    def test_each_program_has_a_bad_and_a_good_example(self):
        for cid, slots in EXAMPLES.items():
            for slot, examples in slots.items():
                with self.subTest(f"{cid} {slot}"):
                    self.assertTrue(any(ex["flags"] for ex in examples), "no example where it flags")
                    self.assertTrue(any(not ex["flags"] for ex in examples), "no example where it does not")

    def test_every_program_has_examples(self):
        """Every convention program_checks.py runs: each slot with a program has examples; each slot
        without one is in ai_only and the review marks it "unsupported"."""
        plain = {"text": "theorem foo : True := trivial\n", "flags": []}
        slots = {}
        for c in json.loads(pc.SORTED.read_text()):
            if c["bin"] in pc.SIDES:
                for s, r in run(f"C{c['id']}", plain).items():
                    slots[f"C{c['id']} {s}"] = r["status"]
        examples = {f"{cid} {s}" for cid, ss in EXAMPLES.items() for s in ss}
        self.assertEqual(sorted(k for k, v in slots.items() if v == "unsupported"), sorted(AI_ONLY))
        self.assertEqual(sorted(set(slots) - set(AI_ONLY)), sorted(examples))



# ---- Steps inside the programs, checked on their own -------------------------------------------
# What flagged lines alone cannot show: the exact output of a Lean-fed step (info_checks.py
# sort_facts' "refine", redundant_qualifiers, nested_by; program_checks.py apply_refine), and that
# the study's stricter checks (C60, C289) flag nothing outside the regex they replaced. Carried
# over unchanged from the earlier per-convention test files.

def _local(line, col, prop, is_let=False, tactic="Lean.Parser.Tactic.tacticHave__", cls=False):
    return {"kind": "local", "line": line, "col": col, "tactic": tactic, "name": "h",
            "prop": prop, "class": cls, "is_let": is_let}


C26_FACTS = [
    _local(10, 2, True),                       # `have h : P`: a proposition -> not a C26 violation
    _local(20, 2, False),                      # `have x : ℕ`: data -> C18 B and C26 B flag
    _local(30, 2, True), _local(30, 2, False),  # one `have` introducing a proof and a datum: kept
    _local(40, 2, True, is_let=True),          # `let h : P`: C18 B flag; says nothing about C26
    _local(50, 2, True, tactic="Lean.Parser.Tactic.tacticHaveI__"),   # haveI: not a plain `have`
]


def _rule(known=True, proof=True, iff=False, eq_var=False):
    return {"known": known, "proof": proof, "iff": iff, "eq_var": eq_var}


def _step(line, rules, tactic="rw", star=False):
    return {"kind": "rewrite", "line": line, "col": 2, "tactic": tactic, "star": star, "rules": rules}


REWRITE_FACTS = [
    _step(10, [_rule()]),                              # `rw [add_comm]`: removable for all three
    _step(20, [_rule(), _rule(eq_var=True)]),          # `rw [foo, h]`, h : x = t   -> C166 keeps
    _step(30, [_rule(proof=False)]),                   # `rw [myDef]`               -> C98 keeps
    _step(40, [_rule(iff=True)]),                      # `rw [not_lt]`              -> C38 keeps
    _step(50, [_rule(known=False, proof=False)]),      # a term Lean did not explain -> all keep
    _step(60, [], tactic="simp", star=True),           # `simp [*]`: any hypothesis -> C166, C38 keep
    _step(70, [], tactic="simp_all"),                  # same
    _step(80, [], tactic="simp"),                      # bare `simp`: removable for all three
    _step(90, [_rule()]), _step(90, [_rule(iff=True)]),  # one step run twice (`<;>`): one run is enough
]


def _arith(line, known, nat_int, tactic="linarith"):
    return {"kind": "arith", "line": line, "col": 4, "tactic": tactic, "known": known,
            "nat_int": nat_int}


C201_FACTS = [
    _arith(10, True, False),                           # goal `a ≤ b` over ℝ   -> removable
    _arith(20, True, True, tactic="omega"),            # goal over ℕ           -> stays
    _arith(30, False, False),                          # goal `False`, or `at h` -> stays
    _arith(40, True, False), _arith(40, True, True),   # `<;> linarith`: one run over ℤ -> stays
]

C261_TEXT = "\n".join([
    "open Real",                                   # 1  `open` line: never tried
    "theorem a : Real.sqrt 4 = 2 := by",           # 2  a `theorem` line: never tried, as in trial_edits.py
    "  rw [Real.sqrt_eq, Foo.bar]",                # 3  Real. col 6 confirmed, Foo. col 20 not
    "  exact Real.sqrt_nonneg (Real.sqrt 2)",      # 4  Real. col 8 confirmed, col 26 not
    "  simp [Set.indicator]",                      # 5  Set. col 8: Lean reported nothing
    "  exact Set.mem_univ x",                      # 6  Set. col 8: read twice, once not the same
])


def _q(line, col, same):
    return {"kind": "qualified", "line": line, "col": col, "name": "X.y", "same": same}


C261_FACTS = [_q(2, 12, True), _q(3, 6, True), _q(3, 20, False), _q(4, 8, True), _q(4, 26, False),
              _q(6, 8, True), _q(6, 8, False)]

C36_TEXT = "\n".join([
    "theorem a : P := by",                 # 1  top-level `by`: not nested
    "  have h : Q := by simp",             # 2  nested
    "  exact foo (by simp) h",             # 3  nested
    "theorem b : P := foo (by simp)",      # 4  inside a term, but no tactic block around it
    "-- by the way",                       # 5  a comment, not a `by` block
    "theorem c : P := by_contra h",        # 6  `by_contra` is another word
]) + "\n"


def _by(line, text, nested):
    return {"kind": "by", "line": line, "col": C36_TEXT.split("\n")[line - 1].index(text), "nested": nested}


C36_FACTS = [_by(1, "by", False), _by(2, "by simp", True), _by(3, "by simp", True), _by(4, "by simp", False)]


C283_TEXT = "\n".join([
    "example : x ^ 2 = y := by",        # line 1: exponent, col 14        -> not flagged
    "  have h := foo 3",                # line 2: argument, col 16        -> flagged
    "  exact bar (x ^   2) 5",          # line 3: exponent col 19 (spaces), argument col 22
])


def _numeral(line, col):
    return {"kind": "numeral", "line": line, "col": col}


def _old_and_new(check, regex, text):
    """A study check and the regex it replaced, on the same made-up file: (old, new) places."""
    from checks import untyped_binders, proof_starts_with_intro  # noqa: F401  (the study's)
    from cov import Source, run_program
    with tempfile.TemporaryDirectory() as tmp:
        (pathlib.Path(tmp) / "T.lean").write_text(text)
        src = {"T.lean": Source(tmp, "T.lean")}
        new = check(["T.lean"], src, None, tmp, {}, None)
        old = run_program({"program": "regex", "params": {"regex": regex}}, ["T.lean"], src, None, tmp)
    return old, new


class TestSteps(unittest.TestCase):
    def test_c26_sort_facts(self):
        lines, refine = info_checks.sort_facts(C26_FACTS, "")
        self.assertEqual(lines["C26"], {20, 30})
        self.assertEqual(lines["C18"], {20, 30, 40})
        # only the `have` at line 10 has every name typed as a proposition
        self.assertEqual(refine["C26"]["A"], [{"line": 10, "col": 2}])

    def test_apply_refine(self):
        side = {"status": "flags", "approx": "every have",
                "flagged": [{"line": 10, "col": 2}, {"line": 10, "col": 9}, {"line": 20, "col": 2}]}
        pc.apply_refine(side, [{"line": 10, "col": 2}, {"line": 99, "col": 0}], "prop")
        # exact (line, col) only: the flag at (10, 9) stays
        self.assertEqual(side["flagged"], [{"line": 10, "col": 9}, {"line": 20, "col": 2}])
        self.assertEqual((side["status"], side["refined"]), ("flags", True))
        self.assertIn("1 flags removed: prop", side["approx"])

    def test_apply_refine_to_pass(self):
        side = {"status": "flags", "flagged": [{"line": 10, "col": 2}]}
        pc.apply_refine(side, [{"line": 10, "col": 2}], "prop")
        self.assertEqual((side["status"], side["flagged"]), ("pass", []))

    def test_apply_refine_nothing_to_remove(self):
        side = {"status": "flags", "approx": "x", "flagged": [{"line": 5, "col": 0}]}
        pc.apply_refine(side, [{"line": 10, "col": 2}], "prop")
        self.assertEqual(side, {"status": "flags", "approx": "x", "flagged": [{"line": 5, "col": 0}]})

    def test_rewrite_refine(self):
        """C166 / C98 / C38 A: which rw/simp steps Lean shows may be removed (all at column 2)."""
        _, refine = info_checks.sort_facts(REWRITE_FACTS, "")
        for cid, removed in (("C166", [10, 30, 40, 80, 90]), ("C98", [10, 20, 40, 60, 70, 80, 90]),
                             ("C38", [10, 20, 30, 80])):
            self.assertTrue(all(x["col"] == 2 for x in refine[cid]["A"]))
            self.assertEqual([x["line"] for x in refine[cid]["A"]], removed)
        _, refine = info_checks.sort_facts([], "")
        self.assertEqual([refine[c]["A"] for c in ("C166", "C98", "C38")], [[], [], []])

    def test_c201_refine(self):
        """C201 A: only goals Lean shows are not over ℕ or ℤ are removed."""
        _, refine = info_checks.sort_facts(C201_FACTS, "")
        self.assertEqual(refine["C201"]["A"], [{"line": 10, "col": 4}])

    def test_c261_redundant_qualifiers(self):
        """C261 B: only lines where every such qualifier is confirmed; nothing without facts."""
        self.assertEqual(info_checks.redundant_qualifiers(C261_FACTS, C261_TEXT),
                         [{"line": 3, "edit": "drop Real."}])
        self.assertEqual(info_checks.redundant_qualifiers([], C261_TEXT), [])
        ls = C261_TEXT.split("\n")
        self.assertEqual((ls[1][12:17], ls[2][6:11], ls[2][20:24], ls[3][8:13], ls[3][26:31],
                          ls[4][8:12], ls[5][8:12]),
                         ("Real.", "Real.", "Foo.", "Real.", "Real.", "Set.", "Set."))

    def test_c36_nested_by(self):
        """C36 A: nested `by` blocks; no answer (None) when Lean and the text disagree."""
        side = info_checks.nested_by(C36_FACTS, C36_TEXT)
        self.assertEqual(side["status"], "flags")
        self.assertEqual(side["flagged"], [{"line": 2, "col": 16}, {"line": 3, "col": 13}])
        self.assertEqual(info_checks.nested_by([], "theorem a : P := foo\n")["status"], "pass")
        self.assertIsNone(info_checks.nested_by(C36_FACTS[:3], C36_TEXT))
        self.assertIsNone(info_checks.nested_by([], C36_TEXT))

    def test_c60_within_the_old_regex(self):
        from checks import INTRO_START, proof_starts_with_intro
        old, new = _old_and_new(proof_starts_with_intro, INTRO_START.pattern, EXAMPLES["C60"]["A"][0]["text"])
        self.assertTrue(new <= old)
        self.assertEqual({ln for _, ln, _ in old - new}, {3, 8, 13})   # 13: the `let`'s `:=`

    def test_c289_within_the_old_regex(self):
        """Everything flagged is flagged by the old whole-file regex, or is a bracketless binder;
        the old regex is the one the mapping's note says the check replaced."""
        from checks import BARE_GROUP, untyped_binders
        old, new = _old_and_new(untyped_binders, BARE_GROUP.pattern, EXAMPLES["C289"]["A"][0]["text"])
        self.assertEqual({(x[1], x[2]) for x in new - old}, {(5, 6), (5, 8)})
        note = json.loads(pc.MAPPING.read_text())["289"]["A"]["note"]
        self.assertIn(BARE_GROUP.pattern, note)

    def test_c283_exponents(self):
        """C283 A: a numeral Lean typed ℕ is flagged, except an exponent (directly after `^`);
        without the source line nothing can be shown, so the flag stays."""
        ls = C283_TEXT.split("\n")
        self.assertEqual((ls[0][14], ls[1][16], ls[2][19:23]), ("2", "3", "2) 5"))
        lines, _ = info_checks.sort_facts([_numeral(1, 14), _numeral(2, 16), _numeral(3, 19)], C283_TEXT)
        self.assertEqual(lines["C283"], {2})
        lines, _ = info_checks.sort_facts([_numeral(3, 19), _numeral(3, 22)], C283_TEXT)
        self.assertEqual(lines["C283"], {3})
        lines, _ = info_checks.sort_facts([_numeral(1, 14)], "")
        self.assertEqual(lines["C283"], {1})

    def test_where_body_trials(self):
        """A declaration given by `where` fields: its trial edits replace the whole field list (C218
        `:= inferInstance`, C130/C544 `:= rfl`), and C567/C710's `#synth` gets the type alone;
        line numbers stay the same."""
        def edits(text):
            code, _ = trial_edits.mask_code(text)
            return {(c, desc): new for convs, _, desc, new in trial_edits.ab_candidates(text, code)
                    for c in convs}
        e = edits("instance : Inhabited Foo where\n  default := ⟨0⟩\n")
        self.assertEqual(e[("C218", "instance body → inferInstance")],
                         "instance : Inhabited Foo := inferInstance\n\n")
        self.assertEqual(e[("C567", "delete instance, #synth its type")], "#synth Inhabited Foo\n\n")
        e = edits("theorem foo : True ↔ True where\n  mp h := h\n  mpr h := h\n")
        self.assertEqual(e[("C130", "proof → rfl")], "theorem foo : True ↔ True := rfl\n\n\n")

    def test_c107_lhs_simplifies(self):
        """C107 full: which Batteries simpNF reports say a left-hand side simplifies (messages as
        #lint printed them on a scratch file); `*` alone means the lemma's own hypotheses did it."""
        f = lean_linters.lhs_simplifies
        self.assertTrue(f("Left-hand side simplifies from myf (id n + 0) * 2 to n * 2 using simp only "
                          "[*, @id_eq, Nat.add_zero, t6] Try to change the left-hand side to the simplified term!"))
        self.assertTrue(f("simp can prove this: by simp only [*, t6] One of the lemmas above could be a duplicate."))
        self.assertFalse(f("Left-hand side simplifies from f x to f y using simp only [*] Try"))
        self.assertFalse(f("Left-hand side does not simplify, when using the simp lemma on itself. This usually"))


if __name__ == "__main__":
    unittest.main()
