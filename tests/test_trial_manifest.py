"""trial_edits.py `trial_manifest`: what lean/TrialRunner.lean is told about each trial."""
import pathlib
import tempfile
import unittest

import helpers  # noqa: F401  (sets the import paths)
import trial_edits as te

TEXT = "open Real\n\ntheorem a (x : ℝ) : x ≤ x := by\n  simp\n"


class TestTrialManifest(unittest.TestCase):
    def test_start_is_a_byte_offset(self):
        edited = TEXT.replace("  simp", "  rfl")
        with tempfile.TemporaryDirectory() as tmp:
            m = te.trial_manifest(TEXT, [(["C219"], 4, "simp → rfl", edited)], "T.lean",
                                  "/repo/T.lean", tmp, 4)
            t = m["trials"][0]
            self.assertEqual(pathlib.Path(t["path"]).read_text(encoding="utf-8"), edited)
        self.assertEqual((m["file"], m["base"], m["threads"]), ("T.lean", "/repo/T.lean", 4))
        # the first changed character is the `s` of `simp`. `ℝ` and `≤` are one character but
        # three bytes each, so the byte offset is 4 more than the character offset.
        chars = TEXT.index("simp")
        self.assertEqual(t["start"], chars + 4)
        self.assertEqual(TEXT.encode("utf-8")[t["start"]:t["start"] + 4], b"simp")


if __name__ == "__main__":
    unittest.main()
