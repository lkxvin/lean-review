"""C26 A refine: info_checks.py `sort_facts` (which `have`s are propositions) and
program_checks.py `apply_refine` (remove exactly those flags)."""
import unittest

import helpers  # noqa: F401  (sets the import paths)
from info_checks import sort_facts
from program_checks import apply_refine


def local(line, col, prop, is_let=False, tactic="Lean.Parser.Tactic.tacticHave__", cls=False):
    return {"kind": "local", "line": line, "col": col, "tactic": tactic, "name": "h",
            "prop": prop, "class": cls, "is_let": is_let}


FACTS = [
    local(10, 2, True),                       # `have h : P`: a proposition -> not a C26 violation
    local(20, 2, False),                      # `have x : ℕ`: data -> C18 B and C26 B flag
    local(30, 2, True), local(30, 2, False),  # one `have` introducing a proof and a datum: kept
    local(40, 2, True, is_let=True),          # `let h : P`: C18 B flag; says nothing about C26
    local(50, 2, True, tactic="Lean.Parser.Tactic.tacticHaveI__"),   # haveI: not a plain `have`
]


class TestC26Refine(unittest.TestCase):
    def test_sort_facts(self):
        lines, refine = sort_facts(FACTS, "")
        self.assertEqual(lines["C26"], {20, 30})
        self.assertEqual(lines["C18"], {20, 30, 40})
        # only the `have` at line 10 has every name typed as a proposition
        self.assertEqual(refine["C26"]["A"], [{"line": 10, "col": 2}])

    def test_apply_refine(self):
        side = {"status": "flags", "approx": "every have",
                "flagged": [{"line": 10, "col": 2}, {"line": 10, "col": 9}, {"line": 20, "col": 2}]}
        apply_refine(side, [{"line": 10, "col": 2}, {"line": 99, "col": 0}], "prop")
        # exact (line, col) only: the flag at (10, 9) stays
        self.assertEqual(side["flagged"], [{"line": 10, "col": 9}, {"line": 20, "col": 2}])
        self.assertEqual((side["status"], side["refined"]), ("flags", True))
        self.assertIn("1 flags removed: prop", side["approx"])

    def test_apply_refine_to_pass(self):
        side = {"status": "flags", "flagged": [{"line": 10, "col": 2}]}
        apply_refine(side, [{"line": 10, "col": 2}], "prop")
        self.assertEqual((side["status"], side["flagged"]), ("pass", []))

    def test_apply_refine_nothing_to_remove(self):
        side = {"status": "flags", "approx": "x", "flagged": [{"line": 5, "col": 0}]}
        apply_refine(side, [{"line": 10, "col": 2}], "prop")
        self.assertEqual(side, {"status": "flags", "approx": "x", "flagged": [{"line": 5, "col": 0}]})


if __name__ == "__main__":
    unittest.main()
