#!/usr/bin/env python3
"""Which files run_all.sh still has to review, read from the report folders themselves.

A file counts as reviewed when its folder in reports/ holds a finished review of it:
reports/<folders of the file>/<file name>_<date>[_n]/ with
  - reviewed.txt naming the file ("file: ...") and saying every AI call gave a usable answer
    ("AI step exit code: 0", and "correctness AI step exit code: 0" when that line is there: only
    reports made from 2026-12-03 until 2026-12-18, when a correctness check also ran, have it),
    which is when review_file.py exits 0;
  - conventions.md and results.json.
So deleting (or moving away) a file's report folders makes run_all.sh review it again.

A reviewed file is "current" when one of its finished reports was made by this version of Lean
Review (reviewed.txt's "lean review commit" equals lean_review_version()), else "old"; reports
from before that line was written count as old. run_all.sh skips current files, and old ones too
unless it is given --redo-old (a review costs an AI call, so redoing old reviews is a choice).

Usage: python3 review_status.py <reports dir> < file list
The list has one .lean path per line, relative to the reviewed repo. Prints one line per file:
<file> TAB <todo | current | old> TAB <its newest finished report folder, or nothing>
"""
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent


def lean_review_version():
    """This copy's commit, plus " + uncommitted changes" when its tracked files differ from it
    (the line review_file.py writes into reviewed.txt as "lean review commit")."""
    head = subprocess.run(["git", "-C", str(HERE), "rev-parse", "HEAD"],
                          capture_output=True, text=True).stdout.strip() or "unknown (not a git clone)"
    if subprocess.run(["git", "-C", str(HERE), "status", "--porcelain", "--untracked-files=no"],
                      capture_output=True, text=True).stdout.strip():
        head += " + uncommitted changes"
    return head


def finished_reports(reports, rel):
    """The finished report folders of the file rel (repo-relative), oldest first: (folder,
    the "lean review commit" it names, or None)."""
    rel_path = pathlib.PurePosixPath(rel)
    folder = reports / rel_path.parent
    if not folder.is_dir():
        return []
    name = re.compile(re.escape(rel_path.stem) + r"_(\d{4}-\d{2}-\d{2})(?:_(\d+))?")
    found = []
    for d in folder.iterdir():
        m = name.fullmatch(d.name)
        meta = d / "reviewed.txt"
        if not (m and d.is_dir() and meta.is_file()):
            continue
        fields = dict(ln.split(": ", 1) for ln in meta.read_text().splitlines()
                      if ": " in ln and not ln.startswith(" "))
        if fields.get("file") != rel or fields.get("AI step exit code") != "0" \
                or fields.get("correctness AI step exit code", "0") != "0":
            continue
        if not ((d / "conventions.md").is_file() and (d / "results.json").is_file()):
            continue
        found.append(((m.group(1), int(m.group(2) or 1)), d, fields.get("lean review commit")))
    return [(d, v) for _, d, v in sorted(found)]


def status(reports, rel, version):
    """("todo" | "current" | "old", the newest finished report folder or None)."""
    done = finished_reports(reports, rel)
    if not done:
        return "todo", None
    newest = done[-1][0]
    if any(v == version for _, v in done):
        return "current", newest
    return "old", newest


def main():
    reports = pathlib.Path(sys.argv[1])
    version = lean_review_version()
    for line in sys.stdin:
        rel = line.strip()
        if rel:
            s, d = status(reports, rel, version)
            print(f"{rel}\t{s}\t{d or ''}")


if __name__ == "__main__":
    main()
