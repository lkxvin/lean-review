"""C623 B, single-file version (program_checks.py `bare_public_defs`) on a made-up repo."""
import pathlib
import tempfile
import unittest

import helpers
from program_checks import bare_public_defs


class TestC623(unittest.TestCase):
    def test_bare_public_defs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "T.lean").write_text("-- the reviewed file; its text is not read\n")
            (root / "Other.lean").write_text("theorem uses : baz = baz := rfl\n")
            helpers.write_decls(root / "decls.jsonl", [
                helpers.decl("A.foo", "def", 1, 1),       # mentioned in A.foo_spec's statement
                helpers.decl("A.foo_spec", "theorem", 2, 2, type_consts=["A.foo"]),
                helpers.decl("A.bar", "def", 3, 3),       # mentioned nowhere: flagged
                helpers.decl("A.baz", "def", 4, 4),       # `baz` is a word in Other.lean
                helpers.decl("A.inst", "def", 5, 5, instance=True),          # instances are skipped
                helpers.decl("A.hidden", "def", 6, 6, private=True),         # private: not public
                helpers.decl("A.thm", "theorem", 7, 7),                      # not a definition
            ])
            got = bare_public_defs(str(root), "T.lean", str(root / "decls.jsonl"))
        self.assertEqual(got, {(3, 0)})


if __name__ == "__main__":
    unittest.main()
