"""C60 A program (the study's checks.py `proof_starts_with_intro`) on a made-up file."""
import pathlib
import tempfile
import unittest

import helpers  # noqa: F401  (sets the import paths)
from checks import INTRO_START, proof_starts_with_intro
from cov import Source, run_program

LINES = [
    "theorem a : ∀ x, P x := by",                          # 1  flagged: the proof starts with intro
    "  intro x",                                           # 2
    "  have h : ∀ y, Q y := by",                           # 3  not flagged: a `have` inside a's proof
    "    intro y",                                         # 4
    "  exact foo fun z => h z",                            # 5  (no `:=`: never matched)
    "theorem b : ∀ x, P x := fun x => bar x",              # 6  flagged: the proof is a `fun`
    "theorem c : P 0 := by",                               # 7  not flagged: first step is not intro
    "  have h : ∀ y, Q y := fun y => baz y",               # 8  not flagged: a `have` inside c's proof
    "  exact h 0",                                         # 9
    "def d : Nat → Nat := fun n => n + 1",                 # 10 flagged: the definition's own `:=`
    "instance : Foo Nat where",                            # 11
    "  bar := fun n => n",                                 # 12 flagged: no own `:=` found (`where`)
    "theorem e : let f := fun n => n; f 0 = 0 := by",      # 13 the `let`'s `:=`: not flagged; own `:=`:
    "  intro f",                                           # 14 flagged (line 13)
]
EXPECT = {(1, 21), (6, 21), (10, 18), (12, 6), (13, 41)}


class TestC60(unittest.TestCase):
    def run_both(self):
        with tempfile.TemporaryDirectory() as tmp:
            (pathlib.Path(tmp) / "T.lean").write_text("\n".join(LINES) + "\n")
            src = {"T.lean": Source(tmp, "T.lean")}
            new = proof_starts_with_intro(["T.lean"], src, None, tmp, {}, None)
            old = run_program({"program": "regex", "params": {"regex": INTRO_START.pattern}},
                              ["T.lean"], src, None, tmp)
        return old, new

    def test_only_a_declarations_own_assignment_is_flagged(self):
        _, new = self.run_both()
        self.assertEqual({(ln, col) for _, ln, col in new}, EXPECT)

    def test_flags_are_a_subset_of_the_old_regex(self):
        old, new = self.run_both()
        self.assertTrue(new <= old)
        self.assertEqual({ln for _, ln, _ in old - new}, {3, 8, 13})   # 13: the `let`'s `:=`


if __name__ == "__main__":
    unittest.main()
