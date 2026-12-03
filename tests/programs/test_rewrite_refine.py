"""C166 / C98 / C38 A refine: info_checks.py `sort_facts` on made-up "rewrite" facts (what
InfoFacts.lean reports for each rw/simp step)."""
import unittest

import helpers  # noqa: F401  (sets the import paths)
from info_checks import sort_facts


def rule(known=True, proof=True, iff=False, eq_var=False):
    return {"known": known, "proof": proof, "iff": iff, "eq_var": eq_var}


def step(line, rules, tactic="rw", star=False):
    return {"kind": "rewrite", "line": line, "col": 2, "tactic": tactic, "star": star, "rules": rules}


FACTS = [
    step(10, [rule()]),                              # `rw [add_comm]`: removable for all three
    step(20, [rule(), rule(eq_var=True)]),           # `rw [foo, h]`, h : x = t   -> C166 keeps
    step(30, [rule(proof=False)]),                   # `rw [myDef]`               -> C98 keeps
    step(40, [rule(iff=True)]),                      # `rw [not_lt]`              -> C38 keeps
    step(50, [rule(known=False, proof=False)]),      # a term Lean did not explain -> all keep
    step(60, [], tactic="simp", star=True),          # `simp [*]`: any hypothesis -> C166, C38 keep
    step(70, [], tactic="simp_all"),                 # same
    step(80, [], tactic="simp"),                     # bare `simp`: removable for all three
    step(90, [rule()]), step(90, [rule(iff=True)]),  # one step run twice (`<;>`): one run is enough
]


class TestRewriteRefine(unittest.TestCase):
    def removed(self, cid):
        _, refine = sort_facts(FACTS, "")
        self.assertTrue(all(x["col"] == 2 for x in refine[cid]["A"]))
        return [x["line"] for x in refine[cid]["A"]]

    def test_c166(self):
        self.assertEqual(self.removed("C166"), [10, 30, 40, 80, 90])

    def test_c98(self):
        self.assertEqual(self.removed("C98"), [10, 20, 40, 60, 70, 80, 90])

    def test_c38(self):
        self.assertEqual(self.removed("C38"), [10, 20, 30, 80])

    def test_no_fact_no_removal(self):
        _, refine = sort_facts([], "")
        self.assertEqual([refine[c]["A"] for c in ("C166", "C98", "C38")], [[], [], []])


if __name__ == "__main__":
    unittest.main()
