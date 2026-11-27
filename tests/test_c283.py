"""C283 A: info_checks.py `sort_facts` flags a numeral Lean typed ℕ with no expected type,
except an exponent (directly after `^`)."""
import unittest

import helpers  # noqa: F401  (sets the import paths)
from info_checks import sort_facts

TEXT = "\n".join([
    "example : x ^ 2 = y := by",        # line 1: exponent, col 14        -> not flagged
    "  have h := foo 3",                # line 2: argument, col 16        -> flagged
    "  exact bar (x ^   2) 5",          # line 3: exponent col 19 (spaces), argument col 22
])
assert (TEXT.split("\n")[0][14], TEXT.split("\n")[1][16], TEXT.split("\n")[2][19:23]) == ("2", "3", "2) 5")


def numeral(line, col):
    return {"kind": "numeral", "line": line, "col": col}


class TestC283(unittest.TestCase):
    def test_exponents_are_not_flagged(self):
        lines, _ = sort_facts([numeral(1, 14), numeral(2, 16), numeral(3, 19)], TEXT)
        self.assertEqual(lines["C283"], {2})

    def test_a_line_with_an_exponent_and_another_numeral_stays(self):
        lines, _ = sort_facts([numeral(3, 19), numeral(3, 22)], TEXT)
        self.assertEqual(lines["C283"], {3})

    def test_no_text_means_flagged(self):
        # without the source line nothing can be shown, so the flag stays
        lines, _ = sort_facts([numeral(1, 14)], "")
        self.assertEqual(lines["C283"], {1})


if __name__ == "__main__":
    unittest.main()
