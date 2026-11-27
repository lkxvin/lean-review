"""C289 A program (the study's checks.py `untyped_binders`) on a made-up file."""
import json
import pathlib
import tempfile
import unittest

import helpers
from checks import BARE_GROUP, untyped_binders
from cov import Source, run_program

LINES = [
    "variable {R} (n : Nat)",                              # 1  flagged: {R}
    "theorem a {S} (h : P (f x)) : Q (g y) := by",         # 2  flagged: {S}, (f x), (g y): all in the signature
    "  have h2 (z) : R := foo (f x)",                      # 3  not flagged: inside the body
    "  exact bar (g y)",                                   # 4  not flagged: inside the body
    "def f x y := (x y)",                                  # 5  flagged: x, y (bracketless); (x y) is body
    "theorem b : let c := (d e); c = c := by",             # 6  flagged: (d e); the `let`'s `:=` is not b's
    "  simp (config)",                                     # 7  not flagged: inside the body
    "instance : Foo Nat where",                            # 8
    "  bar := (f x)",                                      # 9  flagged: no `:=` body found (`where`)
    "def g (n : Nat) : Nat := h (n) where",                # 10 flagged: (n): the body has a `where`
    "  h (m) : Nat := m",                                  # 11 flagged: (m): local definition's signature
    "theorem c : True := by",                              # 12
    "  exact (trivial)",                                   # 13 not flagged: inside the body
    "attribute [instance] foo (bar)",                      # 14 flagged: (bar): not in a body
]
EXPECT = {(1, "{R}"), (2, "{S}"), (2, "(f x)"), (2, "(g y)"), (5, "x y :="), (5, "y :="), (6, "(d e)"),
          (9, "(f x)"), (10, "(n) where"), (11, "(m)"), (14, "(bar)")}


class TestC289(unittest.TestCase):
    def run_both(self):
        with tempfile.TemporaryDirectory() as tmp:
            (pathlib.Path(tmp) / "T.lean").write_text("\n".join(LINES) + "\n")
            src = {"T.lean": Source(tmp, "T.lean")}
            new = untyped_binders(["T.lean"], src, None, tmp, {}, None)
            old = run_program({"program": "regex", "params": {"regex": BARE_GROUP.pattern}},
                              ["T.lean"], src, None, tmp)
        return old, new

    def test_untyped_binders(self):
        _, new = self.run_both()
        want = {("T.lean", ln, LINES[ln - 1].index(text)) for ln, text in EXPECT}
        self.assertEqual(new, want)

    def test_subset_of_the_old_regex(self):
        """Everything flagged is either flagged by the old whole-file regex or a bracketless binder."""
        old, new = self.run_both()
        self.assertEqual({(l[1], l[2]) for l in new - old}, {(5, 6), (5, 8)})

    def test_old_regex_is_recorded(self):
        """BARE_GROUP is the regex the mapping's note says the check replaced."""
        note = json.loads((helpers.STUDY / "violation_mapping.json").read_text())["289"]["A"]["note"]
        self.assertIn(BARE_GROUP.pattern, note)


if __name__ == "__main__":
    unittest.main()
