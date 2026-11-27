"""A Lean step's "no warnings" counts as "pass" only if the step finished: lean_linters.lint_problem, info_checks.info_problem and
review_file.program_inputs. The closing lines are the formats Lean prints
(Batteries/Tactic/Lint/Frontend.lean:243-247; lean/InfoFacts.lean:487)."""
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from info_checks import info_problem      # noqa: E402
from lean_linters import lint_problem, parse_lint   # noqa: E402
from review_file import program_inputs    # noqa: E402

ONE = """/tmp/LintOne.lean:4:0: error: -- Found 1 error in 3 declarations (plus 0 automatically generated ones) in MyProject.Foo with 3 linters

/- The `simpNF` linter reports:
SOME SIMP LEMMAS ARE NOT IN SIMP-NORMAL FORM. -/
-- MyProject.Foo
#check @foo /- simp can prove this:
  by simp only [bar]
One of the lemmas above could be a duplicate. -/
"""
NONE = ("/tmp/LintOne.lean:4:0: info: -- Found 0 errors in 3 declarations (plus 0 automatically "
        "generated ones) in MyProject.Foo with 3 linters\n\n-- All linting checks passed!\n")


class LintClosingLine(unittest.TestCase):
    def test_problems_found_and_all_read(self):
        self.assertEqual(len(parse_lint(ONE)), 1)
        self.assertIsNone(lint_problem(ONE, parse_lint(ONE)))

    def test_nothing_found(self):
        self.assertIsNone(lint_problem(NONE, parse_lint(NONE)))

    def test_no_closing_line(self):
        cut = ONE.split("\n", 2)[2]                  # Lean stopped before the closing line
        self.assertIn("no closing line", lint_problem(cut, parse_lint(cut)))

    def test_count_does_not_match(self):
        self.assertIn("found 1 problems, but 0 were read", lint_problem(ONE, []))


class InfoClosingLine(unittest.TestCase):
    def test_finished(self):
        self.assertIsNone(info_problem(["infofacts: 10 trees, 0 errors"]))

    def test_errors(self):
        self.assertIn("2 errors", info_problem(["infofacts: 10 trees, 2 errors"]))

    def test_no_closing_line(self):
        self.assertIn("no closing line", info_problem([]))
        self.assertIn("no closing line", info_problem(["uncaught exception: out of memory"]))


class ExportOnlyIfItSucceeded(unittest.TestCase):
    def test_partial_export_not_used(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = pathlib.Path(tmp)
            for f in ("decls.jsonl", "ext_types.tsv", "lean_linters.json", "trial_edits.json"):
                (out / f).write_text("")
            self.assertEqual(program_inputs(out, False),
                             ["--lint", str(out / "lean_linters.json"),
                              "--trial", str(out / "trial_edits.json")])
            self.assertEqual(program_inputs(out, True)[:4],
                             ["--decls", str(out / "decls.jsonl"),
                              "--ext-types", str(out / "ext_types.tsv")])


if __name__ == "__main__":
    unittest.main()
