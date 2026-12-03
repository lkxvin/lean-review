"""The correctness check: its prompt (ai_review.build_prompt) and how the report reads its answer
(conventions_report.correctness and correctness_md). No AI call."""
import json
import pathlib
import shutil
import tempfile
import unittest

import helpers
import ai_review
import conventions_report as cr


class TestCorrectnessPrompt(unittest.TestCase):
    def prompts(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = pathlib.Path(tmp)
            shutil.copytree(helpers.LOCAL / "rubrics", work / "rubrics")
            (work / "rubrics" / "references").mkdir(exist_ok=True)
            (work / "rubrics" / "references" / "conventions-tasks.md").write_text("TASK LIST\n")
            (work / "numbered.txt").write_text(ai_review.number_lines("theorem t : True := trivial\n"))
            ctx = ai_review.context(work, "T.lean", "local/x", "")
            return (ai_review.build_prompt(work / "rubrics", ctx, "MARK"),
                    ai_review.build_prompt(work / "rubrics", ctx, "MARK", "correctness"))

    def test_each_rubric_gets_its_own_text(self):
        conv, corr = self.prompts()
        self.assertIn("# Mathlib conventions", conv)
        self.assertIn("TASK LIST", conv)                       # the task list: conventions only
        self.assertIn("# Correctness and faithfulness", corr)
        self.assertNotIn("# Mathlib conventions", corr)
        self.assertNotIn("TASK LIST", corr)
        for p in (conv, corr):                                 # same protocol, file and marker
            self.assertIn("# Review agents: shared protocol", p)
            self.assertIn("1 | theorem t : True := trivial", p)
            self.assertIn("MARK", p)

    def test_no_pull_request_wording_left(self):
        text = (helpers.LOCAL / "rubrics" / "correctness.md").read_text()
        for word in ("PR", "`main`", "scope agent", "every new statement"):
            self.assertNotIn(word, text)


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
