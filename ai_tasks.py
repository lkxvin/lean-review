#!/usr/bin/env python3
"""Turn the program results into the AI's task list, following the study's bin definitions.

Definitions, quoted word for word from the convention study's rubric:
  "Fully mechanical: a program exists that returns pass if and only if the convention is
   satisfied."
  "(A): a program flags every violation (pass ⇒ satisfied); flags may be false and an agent
   judges only the flagged locations."
  "(B): a program checks a specific sub-rule; every flag is a confirmed violation; an agent
   always reviews the rest."
  "(C): programs meeting both (A) and (B) exist; pipeline (B) → (A) → remove (B)'s locations →
   agent → output."
What `plan` does with each bin:
  fully mechanical  no AI;
  (A)               Part 1: the A program's flagged lines (none flagged: satisfied, no AI);
  (B)               Part 2: the whole file, with B's lines listed as already confirmed;
  (C)               Part 1: A's flagged lines minus B's lines (compared by line number).
Missing programs:
  - bin 1 with no program: reported "not checked", never given to the AI;
  - A or C with no A program: the agent reviews the whole file for that convention (Part 2),
    skipping any B-confirmed locations.
  - B with no B program: "the rest" is the whole file (Part 2).
The conventions in NOT_APPLICABLE are about changes to existing
code (renames, binder order, compatibility, deprecations) or about PR/commit titles. Lean Review
checks one file with no previous version and no PR, so they cannot be violated: reported "not
applicable", never given to the AI. A PR review would need them back.
The conventions in AFTER_RENAMING judge a file's path or name, which a project follows only once
its files are named and placed as in Mathlib. Their programs still run, the report lists the results in a section of their own (not counted), and they
are never given to the AI.

Writes the task list as Markdown (spliced into the conventions prompt in place of the old
347-convention list) and a JSON record of exactly what was asked.

Usage: python ai_tasks.py <program_checks.json> <out.md> <out.json>
"""
import json
import pathlib
import sys

# Each one's program is "[outside-S]" in violation_mapping.json, and the convention itself is
# about a change or a PR, not about the code as it stands.
_PREV = "not applicable: needs the previous version of the code (single-file review)"
NOT_APPLICABLE = {
    # bin 2 (A)
    "C275": _PREV, "C340": _PREV, "C412": _PREV, "C454": _PREV,
    "C519": _PREV, "C532": _PREV, "C635": _PREV, "C741": _PREV,
    # bin 3 (B)
    "C557": _PREV, "C617": _PREV, "C650": _PREV,
    "C765": "not applicable: about PR and commit titles (single-file review)",
    "C746": "not applicable: about tests a PR adds for new tactics or extensions (single-file review)",
}

# file names (C725), tests and #eval in library files (C737), umbrella files (C749)
AFTER_RENAMING = {"C725", "C737", "C749"}
_AFTER = "after the renaming: about file paths and names (program result listed, not counted)"


# A flag at line 0 is on the file as a whole (e.g. the order of its imports). The task list
# writes it out, and tells the AI how to answer for it.
WHOLE_FILE = "the file as a whole (answer `lines 0` for it)"


def show_lines(lines):
    return ", ".join(WHOLE_FILE if ln == 0 else str(ln) for ln in lines)


def lines_of(side):
    return sorted({f["line"] for f in side.get("flagged", [])})


def plan(pc):
    part1, part2, no_ai = [], [], []
    for cid, c in pc["conventions"].items():
        b, s = c["bin"], c["sides"]
        if cid in NOT_APPLICABLE:
            no_ai.append((cid, NOT_APPLICABLE[cid]))
            continue
        if cid in AFTER_RENAMING:
            no_ai.append((cid, _AFTER))
            continue
        if b == 1:
            st = s["full"]["status"]
            no_ai.append((cid, "bin 1: program only" if st in ("pass", "flags")
                          else "bin 1: not checked (timed out)" if st == "timed out"
                          else "bin 1: not checked (no program)"))
            continue
        A = s.get("A")
        B = s.get("B")
        confirmed = lines_of(B) if B and B["status"] == "flags" else []
        a_ok = A is not None and A["status"] in ("pass", "flags")
        if b in (2, 4) and a_ok:
            cand = sorted({f["line"] for f in A["flagged"]} - set(confirmed)) if b == 4 else lines_of(A)
            if not cand:
                no_ai.append((cid, f"bin {b}: A program passes" +
                              (" after removing B's locations" if b == 4 else "") + " -> satisfied"))
            else:
                part1.append({"id": cid, "bin": b, "title": c["title"], "body": c["body"],
                              "program": c["program_sentence"].get("A", ""),
                              "candidates": cand, "b_confirmed": confirmed})
        else:
            # bin 3; or bin 2/4 without an A program: the agent reviews the rest of the file
            why = ("B: review the rest" if b == 3 else f"bin {b}: no A program, review whole file")
            part2.append({"id": cid, "bin": b, "title": c["title"], "body": c["body"],
                          "b_confirmed": confirmed, "why": why})
    return part1, part2, no_ai


def markdown(pc, part1, part2):
    out = [f"# Task list for `{pc['file']}`", "",
           "Programs from the convention study have already run. You judge ONLY the items below. "
           "Every other convention is decided by a program or is out of scope: do not report it.", "",
           "## Part 1: judge candidate locations",
           "",
           "A program flagged these lines as possible violations. Its flags may be false. For each "
           "convention, decide which of the listed lines really violate it. Judge only the listed "
           "lines.", ""]
    for t in part1:
        out += [f"### {t['id']}. {t['title']}", "", t["body"].strip(), "",
                f"- Candidate lines: {show_lines(t['candidates'])}"]
        if t["b_confirmed"]:
            out.append(f"- Already confirmed by program (do not report): "
                       f"{show_lines(t['b_confirmed'])}")
        out.append("")
    out += ["## Part 2: review the rest of the file", "",
            "For each convention, find violations anywhere in the file. Lines already confirmed by a "
            "program are listed; do not report them again.", ""]
    for t in part2:
        out += [f"### {t['id']}. {t['title']}", "", t["body"].strip(), ""]
        if t["b_confirmed"]:
            out.append(f"- Already confirmed by program (do not report): "
                       f"{show_lines(t['b_confirmed'])}")
            out.append("")
    return "\n".join(out)


def main(pc_path, md_path, json_path):
    pc = json.loads(pathlib.Path(pc_path).read_text())
    part1, part2, no_ai = plan(pc)
    pathlib.Path(md_path).write_text(markdown(pc, part1, part2))
    pathlib.Path(json_path).write_text(json.dumps(
        {"part1": part1, "part2": part2, "no_ai": dict(no_ai)}, indent=2, ensure_ascii=False))
    return len(part1), len(part2), len(no_ai)


if __name__ == "__main__":
    print(main(*sys.argv[1:4]))
