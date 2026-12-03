"""C36 A, exact: info_checks.py `nested_by` on made-up "by" facts (what InfoFacts.lean reports
for each `by` block of the parsed file)."""
import unittest

import helpers  # noqa: F401  (sets the import paths)
from info_checks import nested_by

TEXT = "\n".join([
    "theorem a : P := by",                 # 1  top-level `by`: not nested
    "  have h : Q := by simp",             # 2  nested
    "  exact foo (by simp) h",             # 3  nested
    "theorem b : P := foo (by simp)",      # 4  inside a term, but no tactic block around it
    "-- by the way",                       # 5  a comment, not a `by` block
    "theorem c : P := by_contra h",        # 6  `by_contra` is another word
]) + "\n"


def by(line, text, nested):
    return {"kind": "by", "line": line, "col": TEXT.split("\n")[line - 1].index(text), "nested": nested}


FACTS = [by(1, "by", False), by(2, "by simp", True), by(3, "by simp", True), by(4, "by simp", False)]


class TestC36(unittest.TestCase):
    def test_nested_by(self):
        side = nested_by(FACTS, TEXT)
        self.assertEqual(side["status"], "flags")
        self.assertEqual(side["flagged"], [{"line": 2, "col": 16}, {"line": 3, "col": 13}])

    def test_pass(self):
        text = "theorem a : P := by\n  simp\n"
        side = nested_by([{"kind": "by", "line": 1, "col": 17, "nested": False}], text)
        self.assertEqual((side["status"], side["flagged"]), ("pass", []))
        self.assertEqual(nested_by([], "theorem a : P := foo\n")["status"], "pass")   # no `by` at all

    def test_none_when_lean_and_text_disagree(self):
        """A `by` word with no block from Lean (or no facts at all): keep the study's result."""
        self.assertIsNone(nested_by(FACTS[:3], TEXT))
        self.assertIsNone(nested_by([], TEXT))


if __name__ == "__main__":
    unittest.main()
