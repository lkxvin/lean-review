"""C471 A program (the study's checks.py `manual_namespace_prefix`) on a made-up file."""
import pathlib
import tempfile
import unittest

import helpers  # noqa: F401  (sets the import paths)
from checks import manual_namespace_prefix
from cov import DeclIndex, Source, load_decls

LINES = [
    "theorem Ball.one : True := trivial",          # 1  flagged: two declarations share `Ball.`
    "theorem Ball.two : True := trivial",          # 2  flagged: same
    "theorem Cube.one : True := trivial",          # 3  not flagged: only one `Cube.` declaration
    "namespace Ball",                              # 4
    "theorem three : Ball.one = Ball.one := rfl",  # 5  flagged twice: `Ball.one` inside namespace Ball
    "end Ball",                                    # 6
    "theorem four : True := Ball.one",             # 7  not flagged: namespace Ball is closed
]


class TestC471(unittest.TestCase):
    def test_manual_namespace_prefix(self):
        with tempfile.TemporaryDirectory() as tmp:
            (pathlib.Path(tmp) / "T.lean").write_text("\n".join(LINES) + "\n")
            names = {1: "Ball.one", 2: "Ball.two", 3: "Cube.one", 5: "Ball.three", 7: "four"}
            helpers.write_decls(pathlib.Path(tmp) / "decls.jsonl",
                                [helpers.decl(n, "theorem", ln, ln, end_col=len(LINES[ln - 1]))
                                 for ln, n in names.items()])
            idx = DeclIndex(load_decls(str(pathlib.Path(tmp) / "decls.jsonl")))
            src = {"T.lean": Source(tmp, "T.lean")}
            got = manual_namespace_prefix(["T.lean"], src, idx, tmp, {}, None)
        first = LINES[4].index("Ball.one")
        second = LINES[4].index("Ball.one", first + 1)
        self.assertEqual(got, {("T.lean", 1, 0), ("T.lean", 2, 0),
                               ("T.lean", 5, first), ("T.lean", 5, second)})


if __name__ == "__main__":
    unittest.main()
