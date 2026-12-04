"""review_status.py: which files run_all.sh still has to review, read from made-up report folders."""
import pathlib
import tempfile
import unittest

import review_status as rs

V = "abc123"      # the version of Lean Review "running" in these tests


def report(reports, folder, file, version=V, ai="0", correctness="0", md=True, js=True):
    """A made-up report folder reports/<folder> for the repo file `file`."""
    d = reports / folder
    d.mkdir(parents=True)
    meta = f"repo: /r\nfile: {file}\ncommit: 1\n"
    if version is not None:
        meta += f"lean review commit: {version}\n"
    meta += f"model: m\nAI step exit code: {ai}\n"
    if correctness is not None:
        meta += f"correctness AI step exit code: {correctness}\n"
    meta += "seconds per step (total 1):\n  lake build: 1.0\n"
    (d / "reviewed.txt").write_text(meta)
    if md:
        (d / "conventions.md").write_text("# Conventions report\n")
    if js:
        (d / "results.json").write_text("{}\n")
    return d


class TestStatus(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.reports = pathlib.Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def status(self, file):
        return rs.status(self.reports, file, V)

    def test_no_report_is_todo(self):
        self.assertEqual(self.status("P/A/Foo.lean"), ("todo", None))

    def test_finished_report_by_this_version_is_current(self):
        d = report(self.reports, "P/A/Foo_2026-12-03", "P/A/Foo.lean")
        self.assertEqual(self.status("P/A/Foo.lean"), ("current", d))

    def test_finished_report_by_another_version_is_old(self):
        d = report(self.reports, "P/A/Foo_2026-12-03", "P/A/Foo.lean", version="older")
        self.assertEqual(self.status("P/A/Foo.lean"), ("old", d))

    def test_report_from_before_the_version_line_is_old(self):
        d = report(self.reports, "P/A/Foo_2026-11-27", "P/A/Foo.lean", version=None, correctness=None)
        self.assertEqual(self.status("P/A/Foo.lean"), ("old", d))

    def test_unfinished_reports_do_not_count(self):
        report(self.reports, "P/A/Foo_2026-12-01", "P/A/Foo.lean", ai="1")          # AI call failed
        report(self.reports, "P/A/Foo_2026-12-02", "P/A/Foo.lean", correctness="1") # correctness failed
        report(self.reports, "P/A/Foo_2026-12-03", "P/A/Foo.lean", js=False)        # no results.json
        report(self.reports, "P/A/Foo_2026-12-03_2", "P/A/Foo.lean", md=False)      # no conventions.md
        self.assertEqual(self.status("P/A/Foo.lean"), ("todo", None))

    def test_deleting_the_report_makes_it_todo_again(self):
        d = report(self.reports, "P/A/Foo_2026-12-03", "P/A/Foo.lean")
        for f in d.iterdir():
            f.unlink()
        d.rmdir()
        self.assertEqual(self.status("P/A/Foo.lean"), ("todo", None))

    def test_other_files_reports_do_not_count(self):
        report(self.reports, "P/A/Foo2_2026-12-03", "P/A/Foo2.lean")      # longer name
        report(self.reports, "P/B/Foo_2026-12-03", "P/B/Foo.lean")        # same name, other folder
        report(self.reports, "P/A/Foo_2026-12-03", "P/A/Bar.lean")        # names another file
        report(self.reports, "P/A/Foo", "P/A/Foo.lean")                   # no date: not a report
        self.assertEqual(self.status("P/A/Foo.lean"), ("todo", None))

    def test_current_if_any_report_is_current_newest_is_given(self):
        report(self.reports, "P/A/Foo_2026-12-03", "P/A/Foo.lean")
        d = report(self.reports, "P/A/Foo_2026-12-03_10", "P/A/Foo.lean", version="newer")
        report(self.reports, "P/A/Foo_2026-12-03_2", "P/A/Foo.lean", version="older")
        self.assertEqual(self.status("P/A/Foo.lean"), ("current", d))   # _10 after _2


if __name__ == "__main__":
    unittest.main()
