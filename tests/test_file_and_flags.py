"""The report's "file" part (review_file.file_info: size and versions) and its flag counts
(conventions_report: flagged lines, B confirmed, shown to the AI, AI confirmed/rejected/found
outside the flags), on made-up inputs. No Lean, no AI."""
import json
import pathlib
import tempfile
import unittest

from helpers import decl, write_decls      # first: puts lean-review/ on the import path
import conventions_report as cr
import review_file as rf

LEAN = """import Mathlib

/-!
# A module doc
-/

/-- A docstring. -/
theorem a : True := trivial  -- a comment after code

-- a comment line
/- a block comment /- nested -/
   still a comment -/
def s : String := "-- not a comment"
"""


class TestFileInfo(unittest.TestCase):
    def test_code_lines(self):
        # code: import, theorem, def; comment: the module doc (3), the docstring, the comment
        # line, the block comment (2); blank: 4
        self.assertEqual(rf.code_lines(LEAN), 3)

    def test_declarations(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "decls.jsonl"
            write_decls(path, [
                decl("a", "theorem", 8, 8), decl("b", "theorem", 9, 9),
                decl("s", "def", 13, 13), decl("inst", "def", 14, 14, instance=True),
                decl("S", "structure", 15, 16), decl("S.mk", "ctor", 15, 16),
                decl("S.rec", "rec", 15, 16), decl("a.eq_1", "theorem", 8, 8, internal=True),
                decl("other", "theorem", 1, 1, module="U")])
            self.assertEqual(rf.declarations(path, "T"),
                             {"total": 5, "by_kind": {"theorem": 2, "def": 1, "instance": 1,
                                                      "structure": 1}})
            self.assertIsNone(rf.declarations(None, "T"))       # export did not run
            self.assertIsNone(rf.declarations(pathlib.Path(tmp) / "none.jsonl", "T"))

    def test_file_info_and_its_lines(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            (repo / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
            (repo / "lake-manifest.json").write_text(json.dumps({"packages": [
                {"name": "batteries", "rev": "bbb"}, {"name": "mathlib", "rev": "mmm"}]}))
            info = rf.file_info(repo, LEAN, None, "T")
            self.assertEqual(info["lines"], 13)
            self.assertEqual(info["code_lines"], 3)
            self.assertIsNone(info["declarations"])
            self.assertEqual(len(info["sha256"]), 64)
            self.assertEqual(info["lean_version"], "leanprover/lean4:v4.0.0")
            self.assertEqual(info["mathlib_commit"], "mmm")
            text = rf.file_info_lines(info)
            self.assertIn("lines: 13\ncode lines: 3\n", text)
            self.assertIn("declarations: not run (no declaration export)\n", text)
            self.assertIn("mathlib commit: mmm\n", text)
            # the fingerprint changes with any change to the file
            self.assertNotEqual(rf.file_info(repo, LEAN + " ", None, "T")["sha256"], info["sha256"])

    def test_versions_not_found(self):
        with tempfile.TemporaryDirectory() as tmp:
            info = rf.file_info(pathlib.Path(tmp), "x\n", None, "T")
            self.assertIsNone(info["lean_version"])
            self.assertIsNone(info["mathlib_commit"])
            self.assertIn("lean version: unknown\nmathlib commit: unknown\n", rf.file_info_lines(info))

    def test_copy_to_results(self):
        # each reviewed file gets its own folder in results/, named after it
        with tempfile.TemporaryDirectory() as tmp:
            report, results = pathlib.Path(tmp) / "report", pathlib.Path(tmp) / "results"
            report.mkdir()
            (report / "conventions.md").write_text("md")
            (report / "results.json").write_text("{}")
            old, rf.RESULTS = rf.RESULTS, results
            try:
                md = rf.copy_to_results(report, "P/Basics/Foo.lean")
            finally:
                rf.RESULTS = old
            self.assertEqual(md, results / "P" / "Basics" / "Foo" / "Foo.md")
            self.assertEqual(sorted(x.name for x in md.parent.iterdir()), ["Foo.json", "Foo.md"])
            self.assertEqual((md.parent / "Foo.json").read_text(), "{}")


def side(status, lines=()):
    return {"status": status, "method": "regex", "flagged": [{"line": n} for n in lines]}


class TestFlagCounts(unittest.TestCase):
    """One convention of each kind, then the bins' counts and the per-convention lists."""

    def report(self, tmp, ai_answer=True):
        r = pathlib.Path(tmp)
        conv = {
            "C1": {"bin": 1, "title": "t1", "sides": {"full": side("flags", [3])}},
            "C2": {"bin": 2, "title": "t2", "sides": {"A": side("flags", [5, 7])}},
            "C3": {"bin": 3, "title": "t3", "sides": {"B": side("flags", [9])}},
            "C4": {"bin": 4, "title": "t4", "sides": {"A": side("flags", [5, 9]),
                                                     "B": side("flags", [9])}},
            "C5": {"bin": 2, "title": "t5", "sides": {"A": side("unsupported")}},
            "C6": {"bin": 2, "title": "t6", "sides": {"A": side("pass")}},
        }
        (r / "program_checks.json").write_text(json.dumps({"conventions": conv}))
        (r / "ai_tasks.json").write_text(json.dumps({
            "part1": [{"id": "C2", "candidates": [5, 7], "b_confirmed": []},
                      {"id": "C4", "candidates": [5], "b_confirmed": [9]}],
            "part2": [{"id": "C3", "b_confirmed": [9]}, {"id": "C5", "b_confirmed": []}],
            "no_ai": {"C1": "bin 1: program only", "C6": "bin 2: A program passes -> satisfied"}}))
        if ai_answer:
            (r / "logs").mkdir()
            finding = lambda ev: {"file": "T.lean", "line": 1, "issue": "i", "fix": "f",
                                  "evidence": ev}
            (r / "logs" / "conventions.json").write_text(json.dumps({"verdict_obj": {
                "verdict": "request_changes", "summary": "s",
                "findings": [finding("C2; part 1; lines 5"), finding("C3; part 2; lines 11"),
                             finding("C5; part 2; lines 2")]}}))
        cr.main(r)
        return json.loads((r / "results.json").read_text())

    def test_counts_with_an_ai_answer(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = self.report(tmp)
        f = {b: d["summary"][b]["flags"] for b in ("1", "A", "B", "C")}
        self.assertEqual(f["1"], {"flagged": 1, "b_confirmed": None, "ai_shown": None,
                                  "ai_confirmed": None, "ai_rejected": None,
                                  "ai_found_outside_flags": None})
        self.assertEqual(f["A"], {"flagged": 2, "b_confirmed": 0, "ai_shown": 2, "ai_confirmed": 1,
                                  "ai_rejected": 1, "ai_found_outside_flags": 1})
        self.assertEqual(f["B"], {"flagged": 1, "b_confirmed": 1, "ai_shown": 0, "ai_confirmed": 0,
                                  "ai_rejected": 0, "ai_found_outside_flags": 1})
        self.assertEqual(f["C"], {"flagged": 2, "b_confirmed": 1, "ai_shown": 1, "ai_confirmed": 0,
                                  "ai_rejected": 1, "ai_found_outside_flags": 0})
        e = {x["id"]: x for x in d["conventions"]}
        self.assertEqual((e["C2"]["flagged_lines"], e["C2"]["ai_shown_lines"],
                          e["C2"]["ai_rejected_lines"]), ([5, 7], [5, 7], [7]))
        self.assertEqual((e["C3"]["flagged_lines"], e["C3"]["ai_found_outside_flags"]), ([9], [11]))
        self.assertEqual((e["C4"]["flagged_lines"], e["C4"]["ai_shown_lines"],
                          e["C4"]["ai_rejected_lines"]), ([5, 9], [5], [5]))
        self.assertEqual(e["C5"]["ai_found_outside_flags"], [2])
        self.assertEqual((e["C6"]["flagged_lines"], e["C6"]["ai_rejected_lines"],
                          e["C6"]["ai_found_outside_flags"]), ([], [], None))   # AI not asked
        self.assertIsNone(d["file"])          # no file_info.json (as in older reports)
        self.assertEqual(d["version"], 4)

    def test_no_ai_answer(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = self.report(tmp, ai_answer=False)
        self.assertEqual(d["summary"]["A"]["flags"], {
            "flagged": 2, "b_confirmed": 0, "ai_shown": 2, "ai_confirmed": None,
            "ai_rejected": None, "ai_found_outside_flags": None})
        e = {x["id"]: x for x in d["conventions"]}
        self.assertIsNone(e["C2"]["ai_rejected_lines"])
        self.assertIsNone(e["C3"]["ai_found_outside_flags"])

    def test_md_table(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.report(tmp)
            md = (pathlib.Path(tmp) / "conventions.md").read_text()
        self.assertIn("| (A) | 2 | 0 | 2 | 1 | 1 | 1 |", md)
        self.assertIn("| (1) fully mechanical | 1 | — | — | — | — | — |", md)


class TestOtherLeanFiles(unittest.TestCase):
    def test_skips_temporary_and_vanished_files(self):
        """Another review of the same repo makes and deletes `_trial_` copies while this one reads."""
        from export_decls import other_lean_files
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for f in ("A/B.lean", "A/C.lean", "A/C_trial_x1.lean", ".lake/packages/D.lean", "notes.md"):
                (root / f).parent.mkdir(parents=True, exist_ok=True)
                (root / f).write_text("-- " + f, encoding="utf-8")
            (root / "A/Gone.lean").symlink_to(root / "deleted.lean")     # listed, but not there to read
            self.assertEqual(dict(other_lean_files(root, "A/B.lean")), {"A/C.lean": "-- A/C.lean"})


if __name__ == "__main__":
    unittest.main()
