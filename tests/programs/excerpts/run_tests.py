#!/usr/bin/env python3
"""Run each convention's program on every test case and grade it against the case's label.

A case is a folder C<id>/<case>/ holding test.lean (the Lean text the program reads) and case.json
(what is checked, where the excerpt came from, the edit, and the expected flags). The program is
run as a real review runs it: the study's program with Lean Review's own run_side
(program_checks.py), or, for a slot the study left unsupported, Lean Review's info_checks.py
(Lean info tree). Lean's facts are saved in the case folder (info_checks.json) and reused while
test.lean and lean/InfoFacts.lean are unchanged; info_checks.py's rules are applied on every run.
Programs that read declaration data (the study's `decl` programs) get it as a review does:
test.lean is compiled as the module `test` and export_decls.py (the study's exporter) lists its
declarations; saved in the case folder (decls.json) while test.lean and the exporter are unchanged.
The bin 1 trial-edit conventions (C173, C204, C235, C300, C568) are run as a review runs them:
trial_edits.py on test.lean, its flags for the convention; saved in the case folder
(trial_edits.json) while test.lean and the trial-edit code are unchanged.
C107 (bin 1) is a text program plus a Lean linter (program_checks.LINT_ADDS), so it is run like the
bin A and bin B conventions, below.

Bin A and bin B conventions (study bins 2 and 3) are run as a review runs them: the review's four
Lean steps (declaration export, trial edits, Lean linters, info tree) on test.lean, then
program_checks.py with all their outputs; the slot's flags are read from its result. Saved in the
case folder (programs.json) while test.lean and the code are unchanged.

Grading, fully mechanical (bin 1): ok if each expected violation ([first, last] lines; [0, 0] = the
whole file) holds exactly one flag and no flag is outside them, else FAIL.
Bin A (may over-flag, must not miss), finding only: bad is ok if each expected violation holds at
least one flag; flags elsewhere, and any flag on a good case, are for the AI judge ("to judge").
Bin B (must not false-alarm, may miss): good is ok with no flag; bad is ok if each expected
violation holds a flag and no flag is outside them; a bad case with a violation unflagged and
no flag outside is "missed (B may miss)", not FAIL. When case.json has
`graded_lines` (cases for Lean programs: test.lean is the Mathlib file up to the excerpt), only
flags on those lines are graded; the others are listed in `flagged_outside_excerpt`.

The table's line columns are line numbers in test.lean: expected_lines "3" (one line), "2-3" (a
range holding one flag), "whole file" (case.json [0, 0]), blank (no flag expected); flagged_lines
is one number per flag the program gave.

Hand-off to the AI (bins A and B; no AI is called): in the same run, the review's own code makes
what the AI would get: ai_tasks.py's task list, the file with numbered lines, and ai_review.py's prompt
(--prompt-only). `told_ai` is what the prompt says about the case's convention ("Part 1: 25" = judge
line 25 only; "Part 2, confirmed 387" = review the whole file, line 387 already confirmed; "not
sent"). `handoff` is "ok" when, for every convention in the file, the prompt matches the rubric's
bin rules applied to the programs' flags (expected_told), and the file in the prompt is the whole
file with its own line numbers; else the problems. Bin 1 rows: the AI never sees bin 1; that rule
is checked in every bin A/B file's hand-off.

Writes results.csv and results.xlsx (the same table) next to this script.

Usage (from lean-review/): python3 tests/programs/excerpts/run_tests.py [C123 ...]
  with conventions named: only their cases, printed, results.csv/xlsx not written
"""
import concurrent.futures as cf
import csv
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]                         # lean-review/
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE))
import export_decls                                # noqa: E402
import info_checks                                 # noqa: E402
import trial_edits                                 # noqa: E402
import ai_tasks                                    # noqa: E402
import ai_review                                   # noqa: E402
import program_checks as pc                        # noqa: E402
from cov import DeclIndex, Source, load_decls      # noqa: E402  (the study's code)
from make_cases import MATHLIB, lean_slot          # noqa: E402
from openpyxl import Workbook                      # noqa: E402
from openpyxl.styles import Font, PatternFill      # noqa: E402

PROJECT = pathlib.Path(os.environ.get("LEAN_PROJECT", ROOT.parent / "lean-project"))  # where `lake env lean` finds Mathlib
COLUMNS = ["convention", "slot", "checking_for", "case", "level", "label", "changed", "edit",
           "expected_lines", "flagged_lines", "flagged_outside_excerpt", "result",
           "told_ai", "handoff"]


def describe_edit(case):
    """The results' `edit` column: the edit (bad case; with the level 2 excerpt choice), the near
    miss (a level 2 good case with its own excerpt), or nothing."""
    edit, near = case["edit"], case.get("near_miss")
    if near:
        return f"near miss, line {near['test_line']} (Mathlib {near['mathlib_line']}): {near['what']}"
    if not edit:
        return ""
    excerpt = f" [excerpt: {case['excerpt']['choice']}]" if case.get("excerpt") else ""
    return f"line {edit['test_line']} (Mathlib {edit['mathlib_line']}): {edit['what']}{excerpt}"


def show_span(span):
    """[3, 3] -> "3", [2, 3] -> "2-3", [0, 0] -> "whole file"."""
    a, b = span
    return "whole file" if a == b == 0 else str(a) if a == b else f"{a}-{b}"


def grade(spans, flags, slot="full"):
    """full: every span holds exactly one flag and every flag is in a span. A: every span holds a
    flag; other flags go to the judge (a whole-file flag, line 0, covers every span: in a review it
    sends the whole file to the AI). B: every span holds a flag and every flag is in a
    span; a span with no flag and no flag outside the spans is "missed (B may miss)"."""
    inside = lambda f, s: s[0] <= f <= s[1]
    held = [sum(inside(f, s) for f in flags) for s in spans]
    outside = [f for f in flags if not any(inside(f, s) for s in spans)]
    if slot == "A" and 0 in flags and spans:      # (a good case's whole-file flag is still judged)
        held = [max(n, 1) for n in held]
        outside = [f for f in outside if f != 0]
    if slot == "full":
        return "ok" if all(n == 1 for n in held) and not outside else "FAIL"
    if any(n == 0 for n in held):
        # a B program may miss: a pure miss, with no flag outside the spans, is shown apart from a
        # real FAIL (a B flag where there is no violation)
        return "missed (B may miss)" if slot == "B" and not outside else "FAIL"
    if slot == "A":
        return "to judge" if outside else "ok"
    return "FAIL" if outside else "ok"


def lean_info(folder):
    """InfoFacts.lean's facts for folder/test.lean, saved as folder/info_checks.json and reused
    while test.lean and InfoFacts.lean are unchanged (a sha256 of both is stored). Only Lean's facts are saved;
    info_checks.py's rules (sort_facts) are applied to them on every run."""
    test = folder / "test.lean"
    text = test.read_text(encoding="utf-8")
    # the facts depend on test.lean and on the Lean script that computes them
    digest = hashlib.sha256(text.encode() + info_checks.SCRIPT.read_bytes()).hexdigest()
    saved = folder / "info_checks.json"
    old = json.loads(saved.read_text()) if saved.exists() else {}
    if old.get("sha256") == digest and "facts" in old:
        facts = old["facts"]
    else:
        with lean_slot():
            facts, status = info_checks.info_facts(PROJECT, str(test), 900)
        if not status or not status[0].endswith(" 0 errors"):
            raise RuntimeError(f"{folder}: InfoFacts.lean did not elaborate test.lean cleanly: {status}")
        saved.write_text(json.dumps({"sha256": digest, "infofacts": status, "facts": facts},
                                    indent=1, ensure_ascii=False) + "\n")
    lines, _ = info_checks.sort_facts(facts, text)
    return {c: sorted(ls) for c, ls in lines.items()}


def decl_index(folder):
    """The declarations of folder/test.lean, as review_file.py gets them for a reviewed file:
    test.lean is compiled (as the module `test`) and export_decls.py runs the study's exporter on
    it. Saved as folder/decls.json and reused while test.lean and the exporter are unchanged."""
    text = (folder / "test.lean").read_bytes()
    digest = hashlib.sha256(text + export_decls.EXPORTER.read_bytes()
                            + pathlib.Path(export_decls.__file__).read_bytes()).hexdigest()
    saved = folder / "decls.json"
    old = json.loads(saved.read_text()) if saved.exists() else {}
    if old.get("sha256") != digest or "decls" not in old:
        with lean_slot(), tempfile.TemporaryDirectory(prefix="decls-") as tmp:
            tmp = pathlib.Path(tmp)
            (tmp / "test.lean").write_bytes(text)
            r = subprocess.run(["lake", "env", "lean", "-R", str(tmp), "-o", str(tmp / "test.olean"),
                                "-i", str(tmp / "test.ilean"), str(tmp / "test.lean")],
                               cwd=PROJECT, capture_output=True, text=True)
            if r.returncode != 0:
                raise RuntimeError(f"{folder}: test.lean did not compile: {(r.stdout + r.stderr)[-800:]}")
            os.environ["LEAN_PATH"] = str(tmp)     # where the exporter finds the module `test`
            try:
                status = export_decls.export(PROJECT, "test.lean", tmp / "decls.jsonl")
            finally:
                del os.environ["LEAN_PATH"]
            decls = (tmp / "decls.jsonl").read_text(encoding="utf-8").splitlines()
        saved.write_text(json.dumps({"sha256": digest, "export": status,
                                     "decls": [json.loads(d) for d in decls]},
                                    indent=1, ensure_ascii=False) + "\n")
        old = json.loads(saved.read_text())
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", encoding="utf-8") as f:
        f.writelines(json.dumps(d, ensure_ascii=False) + "\n" for d in old["decls"])
        f.flush()
        return DeclIndex(load_decls(f.name))


def trial_result(folder):
    """trial_edits.py's result for folder/test.lean, as review_file.py runs it on a reviewed file.
    Saved as folder/trial_edits.json and reused while test.lean and the trial-edit code
    (trial_edits.py, lean/TrialRunner.lean) are unchanged."""
    test = folder / "test.lean"
    digest = hashlib.sha256(test.read_bytes() + pathlib.Path(trial_edits.__file__).read_bytes()
                            + trial_edits.RUNNER.read_bytes()).hexdigest()
    saved = folder / "trial_edits.json"
    old = json.loads(saved.read_text()) if saved.exists() else {}
    if old.get("sha256") != digest or "result" not in old:
        with lean_slot(), tempfile.TemporaryDirectory(prefix="trial-") as tmp:
            out = pathlib.Path(tmp) / "trial_edits.json"
            subprocess.run([sys.executable, trial_edits.__file__, str(PROJECT),
                            os.path.relpath(test, PROJECT), "--out", str(out)],
                           capture_output=True, text=True)
            result = json.loads(out.read_text()) if out.exists() else {}
        if not result.get("baseline_ok"):
            raise RuntimeError(f"{folder}: trial edits did not run: {result.get('baseline_error', 'no output')}")
        saved.write_text(json.dumps({"sha256": digest, "result": result}, indent=1,
                                    ensure_ascii=False) + "\n")
        old = json.loads(saved.read_text())
    return old["result"]


CODE = [ROOT / n for n in ("program_checks.py", "export_decls.py", "trial_edits.py",
                                   "lean_linters.py", "info_checks.py", "lean/InfoFacts.lean",
                                   "lean/TrialRunner.lean", "ai_tasks.py", "ai_review.py")] \
    + sorted((ROOT / "study").glob("*")) + sorted((ROOT / "rubrics").rglob("*.md"))


def shake_project(out):
    """A project holding only test.lean, already compiled in `out`, for `lake shake` (C693, C723,
    C732), which reads the files of a project (info_checks.py --shake-in)."""
    d = out / "shake"
    d.mkdir()
    for name in ("test.lean", "test.olean", "test.ilean"):
        shutil.copy(out / name, d / name)
    for extra in out.glob("test.*.*"):         # test.olean.server, test.olean.private (`module` files)
        shutil.copy(extra, d / extra.name)
    shutil.copy(PROJECT / "lean-toolchain", d / "lean-toolchain")
    (d / "lakefile.toml").write_text('name = "test"\n\n[[lean_lib]]\nname = "test"\n')
    return d


def review_programs(folder):
    """{convention: {side: {status, method, lines}}} from the review's program step on
    folder/test.lean (review_file.py step 2b without `lake build`: test.lean is compiled as the
    module `test` instead). Saved as folder/programs.json while test.lean and CODE are unchanged.
    Runs in one of the shared Lean slots (make_cases.lean_slot)."""
    test = folder / "test.lean"
    # the programs see the case's real Mathlib path (C725, C737, C749 judge the path)
    real = json.loads((folder / "case.json").read_text())["source"]["file"]
    h = hashlib.sha256(test.read_bytes())
    h.update(real.encode())
    for f in CODE:
        if f.is_file():
            h.update(f.read_bytes())
    digest = h.hexdigest()
    saved = folder / "programs.json"
    old = json.loads(saved.read_text()) if saved.exists() else {}
    if old.get("sha256") == digest and "conventions" in old:
        return old["conventions"]
    py, rel = sys.executable, os.path.relpath(test, PROJECT)
    with lean_slot(), tempfile.TemporaryDirectory(prefix="programs-") as tmp:
        out = pathlib.Path(tmp)
        (out / "test.lean").write_bytes(test.read_bytes())
        r = subprocess.run(["lake", "env", "lean", "-R", str(out), "-o", str(out / "test.olean"),
                            "-i", str(out / "test.ilean"), str(out / "test.lean")],
                           cwd=PROJECT, capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"{folder}: test.lean did not compile: {(r.stdout + r.stderr)[-800:]}")
        shake = shake_project(out)
        steps = [
            ("declaration export", [py, "-c", "import sys, export_decls; "
                                    "print(export_decls.export(*sys.argv[1:4]))",
                                    str(PROJECT), "test.lean", str(out / "decls.jsonl")]),
            ("trial edits", [py, trial_edits.__file__, str(PROJECT), rel, "--out", str(out / "trial.json")]),
            ("Lean linters", [py, str(ROOT / "lean_linters.py"), str(PROJECT), rel,
                              "--module", "test", "--out", str(out / "lint.json")]),
            ("info tree", [py, str(ROOT / "info_checks.py"), str(PROJECT), rel,
                           "--out", str(out / "info.json"), "--shake-in", str(shake)])]
        env = {**os.environ, "LEAN_PATH": str(out), "PYTHONPATH": str(ROOT)}
        with cf.ThreadPoolExecutor(len(steps)) as pool:
            done = list(pool.map(lambda s: (s[0], subprocess.run(s[1], capture_output=True, text=True,
                                                                  env=env).returncode), steps))
        # program_checks.py reads the file at its real Mathlib path, beside a sibling folder when
        # Mathlib has one (C749), with the exported declarations' module renamed to match
        (out / real).parent.mkdir(parents=True, exist_ok=True)
        (out / real).write_bytes(test.read_bytes())
        if (MATHLIB / real.removesuffix(".lean")).is_dir():
            (out / real.removesuffix(".lean")).mkdir(exist_ok=True)
        if (out / "decls.jsonl").exists():
            module = export_decls.module_name(real)
            lines = [json.loads(ln) for ln in (out / "decls.jsonl").read_text().splitlines() if ln]
            for d in lines:
                if d["module"] == "test":
                    d["module"] = module
            (out / "decls.jsonl").write_text("".join(json.dumps(d, ensure_ascii=False) + "\n"
                                                     for d in lines))
        # the Lean steps are done with out/test.lean (compiled above) and out/shake; drop both so the
        # folder holds the file once, at its real path, as a repo does (C623 searches the other files)
        (out / "test.lean").unlink()
        shutil.rmtree(shake)
        args = [py, str(ROOT / "program_checks.py"), str(out), real]
        export_ok = dict(done)["declaration export"] == 0   # as review_file.program_inputs
        if dict(done)["trial edits"] != 0 or not (out / "trial.json").exists():   # as review_file
            (out / "trial.json").write_text(json.dumps(trial_edits.not_run(
                f"trial_edits.py stopped with an error (exit code {dict(done)['trial edits']})")))
        for flag, name in [("--decls", "decls.jsonl"), ("--ext-types", "ext_types.tsv"),
                           ("--lint", "lint.json"), ("--lint", "info.json"), ("--trial", "trial.json")]:
            if (out / name).exists() and (export_ok or flag == "--lint" or flag == "--trial"):
                args += [flag, str(out / name)]
        subprocess.run(args + ["--out", str(out / "pc.json")], check=True, capture_output=True)
        pc_out = json.loads((out / "pc.json").read_text())["conventions"]
        handoff = ai_handoff(out, test)
    convs = {cid: {s: {"status": side["status"], "method": side.get("method", ""),
                       "lines": sorted({f["line"] for f in side.get("flagged", [])})}
                   for s, side in c["sides"].items()} for cid, c in pc_out.items()}
    saved.write_text(json.dumps({"sha256": digest, "steps": dict(done), "conventions": convs,
                                 "handoff": handoff}, ensure_ascii=False) + "\n")
    return convs


def saved_handoff(folder):
    return json.loads((folder / "programs.json").read_text())["handoff"]


TASKS_REF = "references/conventions-tasks.md"


def ai_handoff(out, test):
    """What a review would give the AI for test.lean, made by the review's own code without
    calling the AI (review_file.py steps 3d-4): ai_tasks.py turns program_checks.py's result
    (out/pc.json) into the task list, ai_review.number_lines numbers every line, and
    ai_review.py --prompt-only writes the prompt (free). Read back from the prompt itself:
      told       {convention: {part, candidates, confirmed}}, one entry per `### C<id>.` heading in
                 the prompt's task list (part 1 = judge the candidate lines, part 2 = review the
                 whole file); candidates/confirmed are the line numbers written under it;
      duplicates conventions with more than one heading;
      file_ok    the prompt's "## File" block, read back line by line ("  12 | text"), is
                 numbered 1, 2, 3, ... and its texts are test.lean's lines in order, all N of
                 them (if it is cut at ai_review.FILE_LIMIT, the prompt must say so and
                 numbered.txt must hold all N)."""
    py = sys.executable
    rubrics = out / "rubrics"
    shutil.copytree(ROOT / "rubrics", rubrics)
    subprocess.run([py, str(ROOT / "ai_tasks.py"), str(out / "pc.json"),
                    str(rubrics / TASKS_REF), str(out / "ai_tasks.json")],
                   check=True, capture_output=True)
    (out / "numbered.txt").write_text(ai_review.number_lines(test.read_text()))
    subprocess.run([py, str(ROOT / "ai_review.py"), str(out), "test.lean",
                    "--repo-name", f"local/{PROJECT.name}", "--mathlib-path", "mathlib",
                    "--out", str(out / "logs"), "--prompt-only"], check=True, capture_output=True)
    prompt = (out / "logs" / "prompt.txt").read_text()

    begin, end = f"[BEGIN REFERENCE: {TASKS_REF}]", f"[END REFERENCE: {TASKS_REF}]"
    ref = prompt[prompt.index(begin):prompt.index(end)]
    part2_at = ref.index("## Part 2")
    heads = list(re.finditer(r"^### (C\d+)\. ", ref, re.M))
    told, dup = {}, []
    nums = lambda m: [0 if x == ai_tasks.WHOLE_FILE else int(x)
                      for x in m.group(1).split(", ")] if m else []
    for i, m in enumerate(heads):
        block = ref[m.end():heads[i + 1].start() if i + 1 < len(heads) else len(ref)]
        if m.group(1) in told:
            dup.append(m.group(1))
        told[m.group(1)] = {
            "part": 1 if m.start() < part2_at else 2,
            "candidates": nums(re.search(r"^- Candidate lines: (.*)$", block, re.M)),
            "confirmed": nums(re.search(r"^- Already confirmed by program \(do not report\): (.*)$",
                                       block, re.M))}

    # read back independently of number_lines: test.lean's lines as Lean counts them (at "\n")
    lines = test.read_text().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    problems = []

    def read_back(block, what):
        got = [re.fullmatch(r" *(\d+) \| (.*)", ln, re.S) for ln in block.split("\n")[:-1]]
        if not all(got) or [int(m.group(1)) for m in got] != list(range(1, len(got) + 1)):
            problems.append(f"{what}: lines not numbered 1, 2, 3, ...")
        return [m.group(2) for m in got if m]

    head = "\n## File\n```\n"
    if head not in prompt:
        problems.append("prompt does not hold the file")
        shown = []
    else:
        start = prompt.index(head) + len(head)
        # the closing fence is the first line starting ``` (every file line starts with a number)
        shown = read_back(prompt[start:prompt.index("\n```", start - 1) + 1], "prompt")
    cut = len(shown) < len(lines)
    if shown != lines[:len(shown)]:
        problems.append("prompt's lines are not test.lean's lines")
    if cut and ("is only its first" not in prompt
                or read_back((out / "numbered.txt").read_text(), "numbered.txt") != lines):
        problems.append("file cut without saying so, or numbered.txt incomplete")
    return {"told": told, "duplicates": dup, "file_ok": not problems, "file_problems": problems,
            "file_cut": cut, "prompt_chars": len(prompt)}


def expected_told(cid, b, sides):
    """What the AI should be told about convention cid, by the rubric's bin definitions (quoted in
    ai_tasks.py's docstring) and ai_tasks.py's rules: None = not sent; else (part, candidates,
    confirmed). Bin 1, not-applicable and after-the-renaming conventions are never sent. B's flags are "already
    confirmed". (A) sends only A's flagged lines (Part 1), none flagged = satisfied, not sent;
    (C) the same with B's lines taken out; with no running A program, (A)/(C) and every (B) go
    to Part 2, the whole file."""
    if b == 1 or cid in ai_tasks.NOT_APPLICABLE or cid in ai_tasks.AFTER_RENAMING:
        return None
    A, B = sides.get("A"), sides.get("B")
    conf = B["lines"] if B and B["status"] == "flags" else []
    if b in (2, 4) and A and A["status"] in ("pass", "flags"):
        cand = [x for x in A["lines"] if x not in conf] if b == 4 else A["lines"]
        return (1, cand, conf) if cand else None
    return (2, [], conf)


def check_handoff(convs, h, bins):
    """[problem, ...] for one file: every convention's entry in the prompt against expected_told,
    plus the file check."""
    problems = list(h["file_problems"]) + [f"{c} sent twice" for c in h["duplicates"]]
    for cid in sorted(set(convs) | set(h["told"]), key=lambda c: int(c[1:])):
        want = expected_told(cid, bins[cid], convs[cid]) if cid in convs else None
        got = h["told"].get(cid)
        got = (got["part"], got["candidates"], got["confirmed"]) if got else None
        if want != got:
            problems.append(f"{cid}: expected {show_told(want)}, prompt has {show_told(got)}")
    return problems


def show_told(t):
    """(1, [654], []) -> "Part 1: 654"; (2, [], [31]) -> "Part 2, confirmed 31"; None -> "not sent"."""
    if t is None:
        return "not sent"
    part, cand, conf = t
    s = f"Part {part}" + (": " + " ".join(map(str, cand)) if cand else "")
    return s + (", confirmed " + " ".join(map(str, conf)) if conf else "")


def run_case(cid, spec, folder):
    """Flagged lines of convention cid's full program on folder/test.lean."""
    if pc.LINT_ADDS.get(cid) == "full":            # C107: text program + Lean linter, as in a review
        side = review_programs(folder)[cid]["full"]
        if side["status"] not in ("pass", "flags"):
            raise RuntimeError(f"{folder}: the full program did not run: {side['status']}")
        return side["lines"]
    if "unsupported" in spec and trial_edits.SIDES.get(cid) == "full":
        return sorted({f["line"] for f in trial_result(folder)["conventions"][cid]["flagged"]})
    if "unsupported" in spec and info_checks.SLOTS.get(cid) == "full":
        return lean_info(folder)[cid]
    have_decls = pc.needs_decls(spec)
    side = pc.run_side(spec, str(folder), "test.lean", {"test.lean": Source(str(folder), "test.lean")},
                       decl_index(folder) if have_decls else DeclIndex({}), have_decls)
    if side["status"] not in ("pass", "flags"):
        raise RuntimeError(f"{folder}: program {side['status']}: {side.get('reason', '')}")
    return sorted({f["line"] for f in side["flagged"]})


SLOT = {1: "full", 2: "A", 3: "B", 4: "C"}
# Bin C (study bin 4): one row per program; each side is graded as its own bin (A: no miss; B: no
# false alarm). A side with no running program (11 of the 71 have no B program) gets no row.
SIDES = {"full": [("full", None)], "A": [("A", "A")], "B": [("B", "B")],
         "C": [("C (A)", "A"), ("C (B)", "B")]}


def warm(job):
    """Fill one case folder's saved results (programs.json, info_checks.json, decls.json,
    trial_edits.json), calling the same functions main() calls for that case. Run by `--jobs N` in
    N worker processes before main()'s own pass, which then reads the saved files; main() itself
    is unchanged, so the rows are the same as without --jobs (speed only). Errors are left for
    main() to raise, in its usual order. Separate processes, not threads: decl_index sets
    LEAN_PATH for the whole process while it runs."""
    folder, cid, full_spec = job
    try:
        if full_spec is None:
            review_programs(folder)
        else:
            run_case(cid, full_spec, folder)
    except Exception as e:                      # main() runs this case again and reports it
        return f"{folder}: {e}"
    return ""


def cases(only):
    """Every case.json, in the order of the results table (filtered to `only` if given)."""
    for path in sorted(HERE.glob("C*/*/case.json"), key=lambda p: (int(p.parts[-3][1:]), int(p.parts[-2].split("_")[1]), not p.parts[-2].startswith("good"))):
        case = json.loads(path.read_text())
        if not only or case["convention"] in only:
            yield path, case


def main():
    args = sys.argv[1:]
    jobs = 1
    if "--jobs" in args:                        # --jobs N: N cases at once (speed only)
        i = args.index("--jobs")
        jobs = int(args[i + 1])
        del args[i:i + 2]
        os.environ["LEAN_SLOTS"] = str(jobs)     # one Lean slot per worker (make_cases.locks)
    only = [x for x in args if x.startswith("C")]
    mapping = json.loads(pc.MAPPING.read_text())
    bins = {f"C{c['id']}": c["bin"] for c in json.loads(pc.SORTED.read_text())}
    if jobs > 1:
        work = []
        for path, case in cases(only):
            cid = case["convention"]
            slot = SLOT[bins[cid]]
            if all(case.get("untested_sides", {}).get(s) for _, s in SIDES[slot]):
                continue
            work.append((path.parent, cid, mapping[cid[1:]]["full"] if slot == "full" else None))
        print(f"filling saved results for {len(work)} case folders, {jobs} at a time…", flush=True)
        with cf.ProcessPoolExecutor(jobs) as pool:
            for k, err in enumerate(pool.map(warm, work), 1):
                if err:
                    print(f"  note: {err[:200]}", flush=True)
                if k % 50 == 0 or k == len(work):
                    print(f"  {k}/{len(work)} done", flush=True)
    rows = []
    for path, case in cases(only):
        cid = case["convention"]
        slot = SLOT[bins[cid]]
        spans = [f["lines"] for f in case["expected_flags"]]
        for label, side_name in SIDES[slot]:
            told = handoff = ""
            why = case.get("untested_sides", {}).get(side_name)
            if why:                                 # no Mathlib excerpt can test this side
                rows.append({"convention": case["convention"], "slot": label,
                             "checking_for": case["checking_for"], "case": case["case"],
                             "level": case["level"], "label": case["label"],
                             "changed": "yes" if case["changed"] else "no",
                             "edit": describe_edit(case),
                             "expected_lines": " ".join(show_span(s) for s in spans),
                             "flagged_lines": "", "flagged_outside_excerpt": "",
                             "result": "not tested", "told_ai": why, "handoff": ""})
                continue
            if side_name is None:
                actual = run_case(cid, mapping[cid[1:]]["full"], path.parent)
            else:
                side = review_programs(path.parent)[cid][side_name]
                if side["status"] not in ("pass", "flags"):
                    if slot == "C":
                        continue
                    raise RuntimeError(f"{path.parent}: the {side_name} program did not run: {side['status']}")
                actual = side["lines"]
                h = saved_handoff(path.parent)
                convs = review_programs(path.parent)
                t = h["told"].get(cid)
                told = show_told((t["part"], t["candidates"], t["confirmed"]) if t else None)
                problems = check_handoff(convs, h, bins)
                handoff = "ok" if not problems else f"{len(problems)} problem(s): " + "; ".join(problems[:3])
            outside = []
            if "graded_lines" in case:
                lo, hi = case["graded_lines"]
                in_excerpt = lambda f: f == 0 or lo <= f <= hi      # 0 = a flag on the whole file
                outside = [f for f in actual if not in_excerpt(f)]
                actual = [f for f in actual if in_excerpt(f)]
            rows.append({"convention": case["convention"], "slot": label, "checking_for": case["checking_for"],
                         "case": case["case"], "level": case["level"], "label": case["label"],
                         "changed": "yes" if case["changed"] else "no", "edit": describe_edit(case),
                         "expected_lines": " ".join(show_span(s) for s in spans),
                         "flagged_lines": " ".join(map(str, actual)),
                         "flagged_outside_excerpt": " ".join(map(str, outside)),
                         "result": grade(spans, actual, side_name or "full"),
                         "told_ai": told if side_name else "never (bin 1)",
                         "handoff": handoff})

    if only:
        for r in rows:
            print(" | ".join(str(r[c]) for c in COLUMNS))
        return

    with open(HERE / "results.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=COLUMNS)
        w.writeheader()
        w.writerows(rows)

    wb = Workbook()
    ws = wb.active
    ws.title = "results"
    ws.append(COLUMNS)
    for cell in ws[1]:
        cell.font = Font(bold=True)
    fail = PatternFill("solid", fgColor="F4CCCC")
    judge = PatternFill("solid", fgColor="FFF2CC")
    b_missed = PatternFill("solid", fgColor="F9CB9C")
    for r in rows:
        ws.append([r[c] for c in COLUMNS])
        if r["result"] in ("FAIL", "to judge", "missed (B may miss)"):
            for cell in ws[ws.max_row]:
                cell.fill = {"FAIL": fail, "to judge": judge,
                             "missed (B may miss)": b_missed}[r["result"]]
    for col, width in zip("ABCDEFGHIJKLMN", [11, 7, 40, 10, 6, 6, 8, 40, 14, 14, 22, 9, 22, 30]):
        ws.column_dimensions[col].width = width
    ws.freeze_panes = "A2"
    wb.save(HERE / "results.xlsx")

    n_fail = sum(r["result"] == "FAIL" for r in rows)
    n_judge = sum(r["result"] == "to judge" for r in rows)
    n_missed = sum(r["result"] == "missed (B may miss)" for r in rows)
    print(f"{len(rows)} cases, {n_fail} FAIL, {n_missed} missed (B may miss), "
          f"{n_judge} to judge; "
          "wrote results.csv and results.xlsx")


if __name__ == "__main__":
    main()
