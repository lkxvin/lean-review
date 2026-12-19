"""The correctness check, no longer run (2026-12-18): how the report still reads its answer in
older reports (conventions_report.correctness and correctness_md). No AI call."""
import json
import pathlib
import shutil
import tempfile
import unittest

import helpers  # noqa: F401  (puts lean-review on the import path)
import conventions_report as cr


class TestCorrectnessReport(unittest.TestCase):
    def report(self, saved):
        tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp)
        if saved is not None:
            (tmp / "logs").mkdir()
            (tmp / "logs" / "correctness.json").write_text(json.dumps(saved))
        return tmp

    def test_no_log_means_no_section(self):
        self.assertIsNone(cr.correctness(self.report(None)))

    def test_findings_listed_file_first_then_by_line(self):
        v = {"verdict": "block", "summary": "One statement is vacuous.", "findings": [
            {"line": "12", "issue": "Hypotheses contradict.", "fix": "Drop h.", "evidence": "l. 12"},
            {"line": 0, "issue": "No witness.", "fix": "Add one.", "evidence": "grep: none"}]}
        got = cr.correctness(self.report({"verdict_obj": v, "attempts": [], "model": "m"}))
        self.assertEqual(got["verdict"], "block")
        self.assertEqual(len(got["findings"]), 2)
        md = cr.correctness_md(got)
        self.assertIn("Verdict: `block`. One statement is vacuous.", md)
        items = [ln for ln in md if ln.startswith("- ")]
        self.assertTrue(items[0].startswith("- **file**: No witness."))
        self.assertTrue(items[1].startswith("- **line 12**: Hypotheses contradict."))

    def test_no_usable_answer(self):
        got = cr.correctness(self.report({"verdict_obj": None, "attempts": []}))
        self.assertIsNone(got["verdict"])
        self.assertEqual(got["findings"], [])
        self.assertTrue(any("AI did not make a judgement" in ln for ln in cr.correctness_md(got)))


if __name__ == "__main__":
    unittest.main()
