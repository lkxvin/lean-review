"""Triggers (triggers.json): for every convention with a trigger, a made-up file where it must
fire and one where it must stay quiet (trigger_examples.json). No Lean, no AI: text searches read
the file, declaration searches read one made-up declaration."""
import json
import pathlib
import tempfile
import unittest

import helpers
import program_checks as pc
from cov import DeclIndex, Source, load_decls

TRIGGERS = json.loads(pc.TRIGGERS.read_text())["triggers"]
EXAMPLES = json.loads((pathlib.Path(__file__).parent / "trigger_examples.json").read_text())["examples"]


def fires(search, example):
    """Whether `search` matches an example: {"text": file} or {"decl": helpers.decl arguments}."""
    with tempfile.TemporaryDirectory() as tmp:
        root = pathlib.Path(tmp)
        (root / "T.lean").write_text(example.get("text", "-- a file\n"))
        idx = DeclIndex({})
        if "decl" in example:
            d = {"concl": "", "binders": [], **example["decl"]}
            helpers.write_decls(root / "d.jsonl", [helpers.decl(line=1, end_line=1, **d)])
            idx = DeclIndex(load_decls(str(root / "d.jsonl")))
        res = pc.run_side(search, str(root), "T.lean", {"T.lean": Source(str(root), "T.lean")},
                          idx, "decl" in example)
    if res["status"] not in ("pass", "flags"):
        raise AssertionError(f"the search did not run: {res}")
    return res["status"] == "flags"


class TestTriggers(unittest.TestCase):
    def test_every_trigger_has_examples(self):
        self.assertEqual(set(TRIGGERS), set(EXAMPLES))

    def test_bins(self):
        """Triggers are for the counted conventions: bins 1 (fully mechanical), A, B and C."""
        bins = {f"C{c['id']}": c["bin"] for c in json.loads(pc.SORTED.read_text())}
        self.assertLessEqual({bins[c] for c in TRIGGERS}, {1, 2, 3, 4})

    def test_fire_and_quiet(self):
        for cid, ex in EXAMPLES.items():
            with self.subTest(cid):
                self.assertTrue(fires(TRIGGERS[cid]["search"], ex["fire"]), "should fire")
                if ex["quiet"] is not None:
                    self.assertFalse(fires(TRIGGERS[cid]["search"], ex["quiet"]), "should stay quiet")


if __name__ == "__main__":
    unittest.main()
