"""C107 full: which Batteries simpNF reports say a left-hand side simplifies
(lean_linters.lhs_simplifies). Messages as `#lint` printed them on a scratch file."""
import unittest

from lean_linters import lhs_simplifies


class TestC107(unittest.TestCase):
    def test_left_hand_side_simplifies(self):
        self.assertTrue(lhs_simplifies(
            "Left-hand side simplifies from myf (id n + 0) * 2 to n * 2 using simp only "
            "[*, @id_eq, Nat.add_zero, t6] Try to change the left-hand side to the simplified term!"))

    def test_simp_can_prove(self):
        self.assertTrue(lhs_simplifies(
            "simp can prove this: by simp only [*, t6] One of the lemmas above could be a duplicate."))

    def test_only_own_hypotheses(self):
        # `*` alone: simplified by the lemma's own hypotheses, not by existing simp lemmas
        self.assertFalse(lhs_simplifies("Left-hand side simplifies from f x to f y using simp only [*] Try"))

    def test_lhs_does_not_simplify(self):
        self.assertFalse(lhs_simplifies(
            "Left-hand side does not simplify, when using the simp lemma on itself. This usually"))


if __name__ == "__main__":
    unittest.main()
