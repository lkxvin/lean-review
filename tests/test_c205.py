"""C205 A: info_checks.py `sort_facts` turns InfoFacts.lean's "numgoal" facts (the last step on
a concrete numeral goal) into flags, except where that step is a written `norm_num`."""
import unittest

import helpers  # noqa: F401  (sets the import paths)
from info_checks import sort_facts


def numgoal(line, norm_num, tactic="Lean.Parser.Tactic.simp"):
    return {"kind": "numgoal", "line": line, "col": 4, "norm_num": norm_num, "tactic": tactic}


class TestC205(unittest.TestCase):
    def test_sort_facts(self):
        facts = [numgoal(97, False),                                  # `· simp [...]` on 4 ^ 4 < ...
                 numgoal(98, True, "Mathlib.Tactic.normNum"),         # closed by norm_num: fine
                 numgoal(99, False, "Lean.Parser.Tactic.decide")]
        lines, _ = sort_facts(facts, "")
        self.assertEqual(lines["C205"], {97, 99})


if __name__ == "__main__":
    unittest.main()
