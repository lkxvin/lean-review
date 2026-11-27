"""C261 B: info_checks.py `redundant_qualifiers` on made-up "qualified" facts (what InfoFacts.lean
reports for each identifier written with a qualifier: does the short name resolve the same)."""
import unittest

import helpers  # noqa: F401  (sets the import paths)
from info_checks import redundant_qualifiers

TEXT = "\n".join([
    "open Real",                                   # 1  `open` line: never tried
    "theorem a : Real.sqrt 4 = 2 := by",           # 2  a `theorem` line: never tried, as in trial_edits.py
    "  rw [Real.sqrt_eq, Foo.bar]",                # 3  Real. col 6 confirmed, Foo. col 20 not
    "  exact Real.sqrt_nonneg (Real.sqrt 2)",      # 4  Real. col 8 confirmed, col 26 not
    "  simp [Set.indicator]",                      # 5  Set. col 8: Lean reported nothing
    "  exact Set.mem_univ x",                      # 6  Set. col 8: read twice, once not the same
])


def q(line, col, same):
    return {"kind": "qualified", "line": line, "col": col, "name": "X.y", "same": same}


FACTS = [q(2, 12, True), q(3, 6, True), q(3, 20, False), q(4, 8, True), q(4, 26, False),
         q(6, 8, True), q(6, 8, False)]


class TestC261(unittest.TestCase):
    def test_only_lines_where_every_such_qualifier_is_confirmed(self):
        self.assertEqual(redundant_qualifiers(FACTS, TEXT),
                         [{"line": 3, "edit": "drop Real."}])

    def test_columns_in_the_made_up_text(self):
        ls = TEXT.split("\n")
        self.assertEqual((ls[1][12:17], ls[2][6:11], ls[2][20:24], ls[3][8:13], ls[3][26:31],
                          ls[4][8:12], ls[5][8:12]),
                         ("Real.", "Real.", "Foo.", "Real.", "Real.", "Set.", "Set."))

    def test_no_facts_nothing_confirmed(self):
        self.assertEqual(redundant_qualifiers([], TEXT), [])


if __name__ == "__main__":
    unittest.main()
