#!/usr/bin/env python3
"""Run trial_edits.py on one file with two engines and compare the results. NEEDS LEAN (minutes),
so it is not part of run.py. Use it after any change to trial_edits.py or lean/TrialRunner.lean.

Compared: the list of trials, each trial's pass/fail, and each convention's flags. Not compared:
seconds, and the error text (the engines may list a different error of the same copy first).

Usage (from lean-review/):
  python3 tests/compare_trial_engines.py <repo> <file> [--old cli|no-batch]
Exit code 0 = identical.
"""
import argparse
import json
import pathlib
import subprocess
import sys
import tempfile

TRIAL_EDITS = pathlib.Path(__file__).resolve().parents[1] / "trial_edits.py"


def run(repo, rel, flags, out):
    subprocess.run([sys.executable, str(TRIAL_EDITS), repo, rel, "--out", str(out), *flags],
                   stderr=subprocess.DEVNULL)
    return json.loads(out.read_text())


def summary(result):
    trials = [(t["line"], t["edit"], t["conventions"], t["still_compiles"]) for t in result["trials"]]
    flags = {c: [(f["line"], f["edit"]) for f in v["flagged"]]
             for c, v in result["conventions"].items()}
    return result["baseline_ok"], trials, flags


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("repo")
    ap.add_argument("file")
    ap.add_argument("--old", choices=["cli", "no-batch"], default="cli",
                    help="what to compare the snapshot engine with (no-batch is the slowest)")
    a = ap.parse_args()
    old_flags = ["--engine", "cli"] + (["--no-batch"] if a.old == "no-batch" else [])
    with tempfile.TemporaryDirectory() as tmp:
        old = run(a.repo, a.file, old_flags, pathlib.Path(tmp) / "old.json")
        new = run(a.repo, a.file, ["--engine", "snapshot"], pathlib.Path(tmp) / "new.json")
    print(f"engines: {old['engine']} ({a.old}) vs {new['engine']}; {len(new['trials'])} trials")
    if new["engine"] != "snapshot":
        print("the snapshot engine did not run (it fell back to cli): nothing was compared")
        sys.exit(2)
    same = summary(old) == summary(new)
    for (l, e, _, p_old), (_, _, _, p_new) in zip(summary(old)[1], summary(new)[1]):
        if p_old != p_new:
            print(f"  line {l} {e}: {a.old} says {'compiles' if p_old else 'fails'}, "
                  f"snapshot says {'compiles' if p_new else 'fails'}")
    print("IDENTICAL" if same else "DIFFERENT")
    sys.exit(0 if same else 1)


if __name__ == "__main__":
    main()
