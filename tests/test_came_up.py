"""Came up: the rule (conventions_report.came_up), which A programs count as plain searches
(program_checks.is_pattern), and that a plain A search's matches are saved before a Lean
refinement removes flags. No Lean, no AI."""
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

import helpers
import conventions_report as cr
import program_checks as pc


class TestRule(unittest.TestCase):
    def test_yes(self):
        self.assertEqual(cr.came_up("violated", None, False), ("yes", []))        # a violation
        self.assertEqual(cr.came_up("satisfied", None, True), ("yes", []))        # a flag
        self.assertEqual(cr.came_up("satisfied", [7, 3], False), ("yes", [3, 7])) # the search
        self.assertEqual(cr.came_up("violated", [], False), ("yes", []))          # violated wins

    def test_no_only_from_a_search_that_ran(self):
        self.assertEqual(cr.came_up("satisfied", [], False), ("no", []))
        self.assertEqual(cr.came_up("AI did not make a judgement", [], False), ("no", []))

    def test_unknown_without_a_search(self):
        self.assertEqual(cr.came_up("satisfied", None, False), ("unknown", []))

    def test_not_counted(self):
        for result in ("not applicable", "after the renaming", "not checked"):
            self.assertEqual(cr.came_up(result, [4], True), (None, []))


class TestIsPattern(unittest.TestCase):
    def test_kinds(self):
        self.assertTrue(pc.is_pattern({"program": "token", "params": {"tokens": ["unfold"]}}))
        self.assertTrue(pc.is_pattern({"program": "union", "params": {"parts": [
            {"program": "token", "params": {}}, {"program": "regex", "params": {}}]}}))
        self.assertFalse(pc.is_pattern({"program": "check", "params": {"name": "x"}}))
        self.assertFalse(pc.is_pattern({"program": "union", "params": {"parts": [
            {"program": "token", "params": {}}, {"program": "check", "params": {"name": "x"}}]}}))
        self.assertFalse(pc.is_pattern({"unsupported": "why"}))
        self.assertFalse(pc.is_pattern(None))

    def test_count(self):
        """144 conventions in bins A and C have a plain A search (study/violation_mapping.json)."""
        m = json.loads(pc.MAPPING.read_text())
        bins = {str(c["id"]): c["bin"] for c in json.loads(pc.SORTED.read_text())}
        self.assertEqual(sum(1 for k, s in m.items() if bins.get(k) in (2, 4)
                             and pc.is_pattern(s.get("A"))), 144)


class TestSavedBeforeRefine(unittest.TestCase):
    """C26's A search flags every `have`; Lean may then remove a flag (info_checks.py "refine").
    The saved matches must still hold the removed line."""
    def run_checks(self, root, lint=None):
        cmd = [sys.executable, str(helpers.LOCAL / "program_checks.py"), str(root), "T.lean",
               "--out", str(root / "out.json")]
        if lint:
            (root / "lint.json").write_text(json.dumps(lint))
            cmd += ["--lint", str(root / "lint.json")]
        subprocess.run(cmd, check=True, capture_output=True)
        return json.loads((root / "out.json").read_text())["conventions"]

    def test_refined_flag_still_came_up(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "T.lean").write_text("theorem t : True := by\n  have h : True := trivial\n"
                                         "  exact h\n")
            before = self.run_checks(root)["C26"]
            flag = before["sides"]["A"]["flagged"]
            self.assertEqual([f["line"] for f in flag], [2])
            after = self.run_checks(root, {"conventions": {}, "refine": {
                "C26": {"A": flag, "why": "test"}}})["C26"]
        self.assertEqual(after["sides"]["A"]["status"], "pass")        # the flag was removed
        self.assertEqual(after["a_pattern_lines"], [2])                # but it came up


if __name__ == "__main__":
    unittest.main()
