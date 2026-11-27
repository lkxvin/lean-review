"""C201 A refine: info_checks.py `sort_facts` on made-up "arith" facts (what InfoFacts.lean reports
for each arithmetic tactic: could the goal be read, and is it over ℕ or ℤ)."""
import unittest

import helpers  # noqa: F401  (sets the import paths)
from info_checks import sort_facts


def arith(line, known, nat_int, tactic="linarith"):
    return {"kind": "arith", "line": line, "col": 4, "tactic": tactic, "known": known,
            "nat_int": nat_int}


FACTS = [
    arith(10, True, False),                           # goal `a ≤ b` over ℝ   -> removable
    arith(20, True, True, tactic="omega"),            # goal over ℕ           -> stays
    arith(30, False, False),                          # goal `False`, or `at h` -> stays
    arith(40, True, False), arith(40, True, True),    # `<;> linarith`: one run over ℤ -> stays
]


class TestC201(unittest.TestCase):
    def test_only_goals_shown_not_over_nat_or_int_are_removed(self):
        _, refine = sort_facts(FACTS, "")
        self.assertEqual(refine["C201"]["A"], [{"line": 10, "col": 4}])


if __name__ == "__main__":
    unittest.main()
