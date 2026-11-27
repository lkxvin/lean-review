"""Trial-edit batching bookkeeping (trial_edits.py): theorem_proofs, plan_batches, apply_edits,
run_batch. Lean is never run: run_batch's compile is replaced by a fake that returns chosen errors."""
import unittest

import helpers  # noqa: F401  (sets the import paths)
import trial_edits as te

LINES = [
    "import Mathlib",                       # 1
    "",                                     # 2
    "/-- doc -/",                           # 3
    "theorem a (x : Nat) : x = x := by",    # 4
    "  simp",                               # 5
    "  rfl",                                # 6
    "",                                     # 7
    "def d : Nat := 1",                     # 8
    "",                                     # 9
    "@[simp]",                              # 10
    "lemma b : True := by",                 # 11
    "  simp",                               # 12
    "  trivial",                            # 13
]
TEXT = "\n".join(LINES) + "\n"


def replace_line(n, new):
    """TEXT with line n replaced (new may hold more or fewer lines)."""
    ls = list(LINES)
    ls[n - 1] = new
    return "\n".join(ls) + "\n"


TRIALS = [
    (["C133"], 5, "delete simp", replace_line(5, "")),                 # 0 proof of a
    (["C133"], 12, "delete simp", replace_line(12, "")),               # 1 proof of b
    (["C219"], 5, "simp → rfl", replace_line(5, "  rfl")),             # 2 proof of a (second edit)
    (["X"], 8, "edit a def", replace_line(8, "def d : Nat := 2")),     # 3 not in a theorem
    (["X"], 4, "edit a statement", replace_line(4, "theorem a (x : Nat) : x = id x := by")),  # 4
    (["X"], 12, "adds a line", replace_line(12, "  simp\n  simp")),    # 5 changes the line count
]


class TestBatching(unittest.TestCase):
    def test_theorem_proofs(self):
        proofs = te.theorem_proofs(TEXT)
        # a: from its docstring (line 3) to the line before `def d`; b: from `@[simp]` to the end
        self.assertEqual([(p[0], p[1]) for p in proofs], [(3, 7), (10, 14)])
        for _, _, ps, pe in proofs:
            self.assertTrue(TEXT[ps:].startswith(":= by"))
            self.assertLess(ps, pe)

    def test_plan_batches(self):
        batches, owner, _ = te.plan_batches(TEXT, TRIALS)
        self.assertEqual(owner, {0: 0, 1: 1, 2: 0})
        # singles first (def, statement, line-count change); then one edit per theorem per batch
        self.assertEqual(batches, [[3], [4], [5], [0, 1], [2]])

    def test_apply_edits(self):
        both = te.apply_edits(TEXT, TRIALS, [0, 1])
        ls = list(LINES)
        ls[4] = ls[11] = ""
        self.assertEqual(both, "\n".join(ls) + "\n")
        self.assertEqual(te.apply_edits(TEXT, TRIALS, [2]), TRIALS[2][3])

    def run_batch(self, errors, timed_out=False):
        """run_batch on trials 0 and 1 together, with a fake compile reporting `errors`."""
        _, owner, proofs = te.plan_batches(TEXT, TRIALS)
        real = te.compile_errors
        te.compile_errors = lambda *a: (not errors, 1.0, errors, timed_out)
        try:
            return te.run_batch(None, "T.lean", TEXT, TRIALS, [0, 1], proofs, owner, 60)
        finally:
            te.compile_errors = real

    def test_run_batch(self):
        # no error: both pass
        self.assertEqual({i: r[0] for i, r in self.run_batch([]).items()}, {0: True, 1: True})
        # an error inside theorem a (lines 3-7): only trial 0 fails
        res = self.run_batch([(6, "T.lean:6:2: error: unsolved goals")])
        self.assertEqual({i: r[0] for i, r in res.items()}, {0: False, 1: True})
        # an error outside both theorems (line 8), or with no position: redo all one by one
        self.assertIsNone(self.run_batch([(8, "T.lean:8:0: error: x")]))
        self.assertIsNone(self.run_batch([(None, "error: x")]))
        self.assertIsNone(self.run_batch([], timed_out=True))
        # a parse error inside theorem b: trial 1 alone, the rest together again
        self.assertEqual(self.run_batch([(12, "T.lean:12:0: error: unexpected token")]),
                         ("split", [1]))


if __name__ == "__main__":
    unittest.main()
