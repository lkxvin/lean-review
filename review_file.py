#!/usr/bin/env python3
"""Lean Review: review ONE file of a local git repo against the 347 mechanical conventions.

Replaces TauCeti's runner/cli.py for this use: no GitHub, no PR, no roadmap, no posting. Steps:
  1. take a repo path and a file path (relative to the repo, or absolute inside it), and
     `lake build` the file's module: only files that compile enter Lean Review. A file that does
     not compile stops here, before any copy, program or AI call, with exit code 3 and no report
     folder;
  2. build a throwaway workspace: code/ = copy of the repo, mathlib/ = the repo's own
     .lake/packages/mathlib source (so the AI can search Mathlib; not made with --no-ai);
  2c. the correctness check, first: one Claude call (ai_review.py --rubric correctness) with
     TauCeti's correctness rubric, edited for one file: does each statement and definition mean
     what it should. Its answer goes to logs/correctness.json; it does not change and is not
     shown to anything below (not run with --no-ai);
  3. programs:
     a. (the build is step 1);
     b. four Lean steps, at the same time (--sequential: one after another):
        export_decls.py (declaration data), trial_edits.py, lean_linters.py, info_checks.py;
     c. program_checks.py: the study's programs for every bin, with the results of (b) merged in;
     d. ai_tasks.py: the AI's task list (Part 1 / Part 2 / no AI), written into a per-run
        rubrics folder as references/conventions-tasks.md;
     --no-ai stops here (free; outputs stay in the workspace);
  4. the AI: the whole file with every line numbered (ai_review.number_lines), given to ai_review.py: one Claude call with the
     conventions rubric (it sends the prompt TauCeti's engine sent; no TauCeti code is run);
  5. report folder reports/<folders of the file>/<file>_<date>[_n]/: every step's output (not ext_types.tsv), the AI's
     answers (logs/correctness.json, logs/conventions.json), reviewed.txt (seconds per step; the
     file's size, fingerprint and Lean/Mathlib versions, also in file_info.json), conventions.md and results.json
     (conventions_report.py); the last two are also copied to results/<folders of the file>/<file>/<file>.md
     and .json (results only, no pipeline files) when both AI calls succeeded.

Usage (from lean-review/; standard Python only):
  python3 review_file.py <repo> <file> [--no-ai] [--model M] [--sequential]
                                       [--jobs N] [--no-program-checks] [--keep-work]
"""
import argparse
import atexit
import concurrent.futures as cf
import datetime
import hashlib
import json
import pathlib
import shutil
import signal
import subprocess
import sys
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from ai_review import number_lines                                # noqa: E402
from conventions_report import main as write_conventions_report   # noqa: E402
from export_decls import module_name                              # noqa: E402
from review_status import lean_review_version                     # noqa: E402
from trial_edits import not_run as trials_not_run                    # noqa: E402

REPORTS = HERE / "reports"
# Results only: the reviewed repo's folders, and for each reviewed file a folder named after it
# holding its conventions.md and results.json, named after the file (MyProject/Basics/Foo.lean ->
# results/MyProject/Basics/Foo/Foo.md and Foo.json). Copies of the report's two files; the newest
# successful review of a file replaces the older one.
RESULTS = HERE / "results"
SKIP = shutil.ignore_patterns(".git", ".lake", "build", ".cache")
NOT_COMPILED = 3    # exit code: the file does not compile, so it was not reviewed (run_all.sh)


def copy_to_results(report, rel):
    """Copy a report's conventions.md and results.json to results/<rel's folders>/<stem>/<stem>.md/.json."""
    rel = pathlib.PurePosixPath(rel)
    target = RESULTS / rel.parent / rel.stem
    target.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(pathlib.Path(report) / "conventions.md", target / f"{rel.stem}.md")
    shutil.copyfile(pathlib.Path(report) / "results.json", target / f"{rel.stem}.json")
    return target / f"{rel.stem}.md"


def comment_spans(text):
    """(start, end) offsets of every comment in text (`--` to the end of the line, `/- ... -/`
    nested, docstrings included), skipping string literals: the scan the study's programs use
    (study/checks.py _comment_spans)."""
    sys.path.insert(0, str(HERE / "study"))
    from checks import _comment_spans
    return _comment_spans(text)


def code_lines(text):
    """Lines that are not blank and not only comment (docstrings count as comment)."""
    keep = list(text)
    for a, b in comment_spans(text):
        for i in range(a, b):
            if keep[i] != "\n":
                keep[i] = " "
    return sum(1 for ln in "".join(keep).splitlines() if ln.strip())


def declarations(decls, module):
    """The file's own declarations from the export (decls.jsonl), by kind: not the ones Lean
    generates (internal names, a structure's constructor and recursor); an instance counts as
    "instance". None if the export is missing."""
    if decls is None or not decls.exists():
        return None
    kinds = {}
    for ln in decls.read_text().splitlines():
        if not ln.strip():
            continue
        d = json.loads(ln)
        if d.get("module") != module or d.get("internal") or d.get("kind") in ("ctor", "rec"):
            continue
        k = "instance" if d.get("instance") else d.get("kind", "?")
        kinds[k] = kinds.get(k, 0) + 1
    return {"total": sum(kinds.values()),
            "by_kind": dict(sorted(kinds.items(), key=lambda kv: (-kv[1], kv[0])))}


def file_info(repo, text, decls, module):
    """The reviewed file's size and the versions it was reviewed at (file_info.json, and lines
    of reviewed.txt): see conventions_report.RESULTS_LAYOUT, "file"."""
    toolchain = repo / "lean-toolchain"
    lean = toolchain.read_text().strip() if toolchain.is_file() else None
    mathlib = None
    manifest = repo / "lake-manifest.json"
    if manifest.is_file():
        try:
            pkgs = json.loads(manifest.read_text()).get("packages", [])
            mathlib = next((x.get("rev") for x in pkgs if x.get("name") == "mathlib"), None)
        except ValueError:
            pass
    return {"lines": len(text.splitlines()), "code_lines": code_lines(text),
            "declarations": declarations(decls, module),
            "sha256": hashlib.sha256(text.encode()).hexdigest(),
            "lean_version": lean, "mathlib_commit": mathlib}


def file_info_lines(info):
    """file_info as "key: value" lines for reviewed.txt."""
    d = info["declarations"]
    decl = ("not run (no declaration export)" if d is None else
            f"{d['total']}" + (" (" + ", ".join(f"{k} {n}" for k, n in d["by_kind"].items()) + ")"
                               if d["by_kind"] else ""))
    return (f"file sha256: {info['sha256']}\nlean version: {info['lean_version'] or 'unknown'}\n"
            f"mathlib commit: {info['mathlib_commit'] or 'unknown'}\n"
            f"lines: {info['lines']}\ncode lines: {info['code_lines']}\ndeclarations: {decl}\n")


def program_inputs(out, export_ok):
    """program_checks.py's input options from the Lean steps' files in `out`. The export's files
    (decls.jsonl, ext_types.tsv) only if the export succeeded: a failed export can leave a partial
    file, which would read as "this declaration is not there". Without them the declaration programs are "not run"."""
    args = []
    if export_ok and (out / "decls.jsonl").exists():
        args += ["--decls", str(out / "decls.jsonl")]
        if (out / "ext_types.tsv").exists():
            args += ["--ext-types", str(out / "ext_types.tsv")]
    for name in ("lean_linters.json", "info_checks.json"):
        if (out / name).exists():
            args += ["--lint", str(out / name)]
    if (out / "trial_edits.json").exists():
        args += ["--trial", str(out / "trial_edits.json")]
    return args


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("repo", help="path to the git repo that holds the file")
    ap.add_argument("file", help="the file to review, relative to the repo")
    ap.add_argument("--keep-work", action="store_true", help="do not delete the workspace")
    ap.add_argument("--no-program-checks", action="store_true",
                    help="skip the four Lean steps (text programs still run; the build check still runs)")
    ap.add_argument("--jobs", type=int, default=0,
                    help="trial edits checked at once (default: trial_edits.py's own default)")
    ap.add_argument("--sequential", action="store_true",
                    help="run the four Lean steps one after another (less RAM; same results)")
    ap.add_argument("--model", default="",
                    help="Claude model for the AI step, e.g. claude-sonnet-5-5 (default: "
                         "ai_review.py's, claude-opus-5-5)")
    ap.add_argument("--build-time-limit", type=int, default=3600,
                    help="seconds `lake build` may take (default 3600); past it, the file counts as "
                         "not compiling and is not reviewed")
    ap.add_argument("--no-ai", action="store_true",
                    help="stop after the task list: programs only, no Claude call, no report "
                         "folder (the workspace is kept and its path printed)")
    a = ap.parse_args()

    # seconds per step, written to reviewed.txt
    t_start = time.time()
    timings, t_last = [], [t_start]

    def step_done(name):
        now = time.time()
        timings.append((name, now - t_last[0]))
        t_last[0] = now

    # 1. inputs
    repo = pathlib.Path(a.repo).resolve()
    f = pathlib.Path(a.file)
    f = (f if f.is_absolute() else repo / f).resolve()
    rel = f.relative_to(repo).as_posix()          # fails loudly if the file is outside the repo
    if not f.is_file():
        sys.exit(f"no such file: {f}")
    head = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                          capture_output=True, text=True).stdout.strip()
    # the version of Lean Review doing the review (its own git, separate from the reviewed repo's);
    # "+ uncommitted changes" when its tracked files differ from that commit. run_all.sh compares
    # it with the version that runs (review_status.py).
    lr_head = lean_review_version()

    # 1b. only files that compile enter Lean Review. The build also
    #     compiles the file's imports, which the Lean steps below need. Time limit: a build
    #     normally takes seconds, or minutes the first time a folder of the repo is built; past it, the file counts as not compiling.
    module = module_name(rel)
    print(f"building {module}…", file=sys.stderr)
    try:
        b = subprocess.run(["lake", "build", module], cwd=repo, capture_output=True,
                           text=True, timeout=a.build_time_limit)
        why, build_log = ("" if b.returncode == 0 else "lake build failed"), b.stdout + b.stderr
    except subprocess.TimeoutExpired:
        why, build_log = f"lake build ran past the {a.build_time_limit} s limit", ""
    if why:
        print(build_log[-3000:], file=sys.stderr)
        print(f"not reviewed: {rel} does not compile ({why}); only files that compile enter "
              "Lean Review")
        sys.exit(NOT_COMPILED)
    step_done("lake build")

    # 2. workspace: code/ + mathlib/ (no roadmap, no .git, no build output). Only the AI reads
    #    them, so --no-ai makes no copies (they are about 170 MB per file). A run that stops before its end (an error, Ctrl-C, a kill
    #    with SIGTERM) deletes the workspace unless --keep-work.
    work = pathlib.Path(tempfile.mkdtemp(prefix="review-file-"))
    print(f"workspace: {work}", file=sys.stderr)
    finished = []                       # set at the two normal ends below

    def clean_up_if_stopped():
        if not finished and not a.keep_work:
            shutil.rmtree(work, ignore_errors=True)
    atexit.register(clean_up_if_stopped)
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))   # so atexit runs on a kill too
    mathlib_args = []
    if not a.no_ai:
        shutil.copytree(repo, work / "code", ignore=SKIP)
        ml = repo / ".lake" / "packages" / "mathlib"
        if ml.is_dir():
            shutil.copytree(ml, work / "mathlib", ignore=SKIP)
            mathlib_args = ["--mathlib-path", "mathlib"]
        else:
            print(f"note: {ml} missing (run `lake exe cache get` in the repo); "
                  "reviewing without Mathlib source", file=sys.stderr)
    step_done("workspace copy")

    # 2b. the per-run rubrics folder: this folder's rubrics/ (TauCeti's shared protocol
    #     _common.md, edited for one file, the conventions rubric and the correctness rubric); the
    #     AI's task list is added to it below. And the whole file, every line numbered, so the AI
    #     never has to count lines itself.
    rubrics_dir = work / "rubrics"
    shutil.copytree(HERE / "rubrics", rubrics_dir)
    (work / "numbered.txt").write_text(number_lines(f.read_text()))
    out = work / "out"
    out.mkdir()

    def ai_cmd(rubric):
        return [sys.executable, str(HERE / "ai_review.py"), str(work), rel, "--rubric", rubric,
                "--repo-name", f"local/{repo.name}", *mathlib_args, "--out", str(out / "logs"),
                *(["--model", a.model] if a.model else [])]

    # 2c. the correctness check, first (one Claude call). Its answer is only reported: the
    #     programs and the conventions call below neither wait on it nor see it.
    rc_correct = "not run (--no-ai)"
    if not a.no_ai:
        print("running ai_review.py --rubric correctness (one claude call; takes a few minutes)…",
              file=sys.stderr)
        rc_correct = subprocess.run(ai_cmd("correctness")).returncode
        step_done("AI correctness check (ai_review.py)")

    # 3. deterministic program checks, before the conventions call (the file's module was built
    #    in 1b).
    trial_json = out / "trial_edits.json"
    decls = out / "decls.jsonl"
    export_ok = False
    # Four Lean steps. Each reads only the repo and writes its own file, so they run at the same
    # time (--sequential: one after another, the old way; same output files).
    lint_json = out / "lean_linters.json"
    info_json = out / "info_checks.json"
    together = ""
    if not a.no_program_checks:
        py = sys.executable
        steps = [   # (name in reviewed.txt, command)
            ("declaration export", [py, str(HERE / "export_decls.py"), str(repo), rel, str(decls)]),
            ("trial edits", [py, str(HERE / "trial_edits.py"), str(repo), rel,
                             *(["--jobs", str(a.jobs)] if a.jobs else []),
                             "--out", str(trial_json)]),
            ("Lean linters", [py, str(HERE / "lean_linters.py"), str(repo), rel,
                              "--out", str(lint_json)]),
            ("info tree", [py, str(HERE / "info_checks.py"), str(repo), rel,
                           "--out", str(info_json)])]

        def run_step(name, cmd):
            t0 = time.time()
            # the export prints only a summary line; its errors are shown below
            r = subprocess.run(cmd, capture_output=(name == "declaration export"), text=True)
            return name, time.time() - t0, r

        print("running the Lean steps: declaration export (study's ExportDecls.lean), trial "
              "edits, Lean linters, info tree…", file=sys.stderr)
        t0 = time.time()
        with cf.ThreadPoolExecutor(1 if a.sequential else len(steps)) as pool:
            done = list(pool.map(lambda s: run_step(*s), steps))
        for name, secs, r in done:
            timings.append((name, secs))
            if name == "declaration export":
                export_ok = r.returncode == 0
                if not export_ok:
                    print(f"note: export failed; declaration checks not run\n{r.stderr[-400:]}",
                          file=sys.stderr)
            # trial_edits.py itself crashed: its conventions are "not run" with the reason,
            # not "unsupported"
            if name == "trial edits" and (r.returncode != 0 or not trial_json.exists()):
                crash = f"trial_edits.py stopped with an error (exit code {r.returncode})"
                print(f"note: {crash}; its conventions are not run", file=sys.stderr)
                trial_json.write_text(json.dumps(trials_not_run(crash)))
        if not a.sequential:
            together = (f"; the four steps after `lake build` ran at the same time, "
                        f"{time.time() - t0:.0f} s together")
        t_last[0] = time.time()
    # The study's violation programs, by bin (full / A / B). Text programs need no build;
    # declaration programs run only if the export above succeeded.
    print("running the study's violation programs (bins 1-4)…", file=sys.stderr)
    subprocess.run([sys.executable, str(HERE / "program_checks.py"), str(repo), rel,
                    *program_inputs(out, export_ok),
                    "--out", str(out / "program_checks.json")], check=True)
    step_done("study programs")
    # ext_types.tsv (8 MB: every theorem outside the file) is read only by the programs above, so
    # it is not kept in the workspace or the report (it adds up to many GB over a large project).
    # --keep-work keeps it.
    if not a.keep_work:
        (out / "ext_types.tsv").unlink(missing_ok=True)
    # The AI's task list (ai_tasks.py), into the per-run rubrics folder as
    # references/conventions-tasks.md.
    subprocess.run([sys.executable, str(HERE / "ai_tasks.py"), str(out / "program_checks.json"),
                    str(rubrics_dir / "references" / "conventions-tasks.md"),
                    str(out / "ai_tasks.json")], check=True)

    step_done("task list")

    # the file's size and the versions it was reviewed at (results.json "file")
    info = file_info(repo, f.read_text(), decls if export_ok else None, module)
    (out / "file_info.json").write_text(json.dumps(info, indent=1))

    def write_meta(folder, rc):
        total = time.time() - t_start
        (folder / "reviewed.txt").write_text(
            f"repo: {repo}\nfile: {rel}\ncommit: {head}\n" + file_info_lines(info) +
            f"lean review commit: {lr_head}\n"
            f"model: {a.model or 'default (claude-opus-5-5)'}\nAI step exit code: {rc}\n"
            f"correctness AI step exit code: {rc_correct}\n"
            f"seconds per step (total {total:.0f}{together}):\n"
            + "".join(f"  {name}: {s:.1f}\n" for name, s in timings))

    if a.no_ai:
        write_meta(out, "not run (--no-ai)")
        print(f"programs only (--no-ai); outputs kept in: {out}")
        finished.append(True)
        sys.exit(0)
    # 4. the AI: the conventions call (ai_review.py), its answer into out/logs/
    print("running ai_review.py --rubric conventions (one claude call; takes a few minutes)…",
          file=sys.stderr)
    rc = subprocess.run(ai_cmd("conventions")).returncode
    step_done("AI review (ai_review.py)")

    # 5. report folder: the file's folders inside the repo, then <file stem>_<date>[_n]
    #    (MyProject/Basics/Foo.lean -> reports/MyProject/Basics/Foo_<date>/)
    base = REPORTS / pathlib.PurePosixPath(rel).parent / f"{f.stem}_{datetime.date.today().isoformat()}"
    dest, n = base, 1
    while dest.exists():
        n += 1
        dest = base.with_name(f"{base.name}_{n}")
    dest.mkdir(parents=True)
    shutil.copytree(out, dest, dirs_exist_ok=True)
    # conventions.md: program results + the AI's findings with their convention ids.
    # It quotes reviewed.txt at its top, so that is written first (and again with the last step).
    write_meta(dest, rc)
    write_conventions_report(dest)
    step_done("report")
    write_meta(dest, rc)
    # only a review with usable answers from both AI calls replaces the file's results, and only
    # it exits 0 (run_all.sh then counts the file as done)
    if rc == 0 and rc_correct != 0:
        print("note: the correctness call gave no usable answer (see logs/correctness.json)",
              file=sys.stderr)
        rc = rc_correct
    if rc == 0:
        copy_to_results(dest, rel)
    if not a.keep_work:
        shutil.rmtree(work, ignore_errors=True)
    finished.append(True)
    print(f"report: {dest}")
    sys.exit(rc)


if __name__ == "__main__":
    main()
