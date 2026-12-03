#!/usr/bin/env python3
"""Came up, on the test cases: every "bad" case of a convention with a search must have a match,
since a planted violation means the convention came up (see conventions_report.came_up). A
convention's search is its trigger (triggers.json), or else its plain A search
(program_checks.is_pattern).

Only the searches that read the text are run here, on each case's test.lean at its real Mathlib
path: free, no Lean, a few seconds. Searches that need declaration data (`decl`, or a union with
a `decl` part) need Lean; they are counted and left out.

Usage (from lean-review/): python3 tests/triggers/check_came_up.py
Prints one line per FAIL and a summary; exit code 1 if any FAIL. Writes nothing.
"""
import json
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
CASES = HERE.parent / "programs/excerpts"       # the Mathlib test cases
sys.path.insert(0, str(HERE.parents[1]))                              # lean-review/
import program_checks as pc                                           # noqa: E402
from cov import DeclIndex, Source                                     # noqa: E402  (the study's)


def main():
    mapping = json.loads(pc.MAPPING.read_text())
    triggers = json.loads(pc.TRIGGERS.read_text())["triggers"]
    bins = {f"C{c['id']}": c["bin"] for c in json.loads(pc.SORTED.read_text())}
    n = {"ok": 0, "FAIL": 0, "needs Lean": 0, "good (no rule)": 0}
    for path in sorted(CASES.glob("C*/*/case.json")):
        case = json.loads(path.read_text())
        cid = case["convention"]
        if cid in triggers:
            spec, what = triggers[cid]["search"], "trigger"
        else:
            spec, what = mapping.get(cid[1:], {}).get("A"), "A search"
            if bins.get(cid) not in (2, 4) or not pc.is_pattern(spec):
                continue
        if case["label"] != "bad":
            n["good (no rule)"] += 1
            continue
        if pc.needs_decls(spec):
            n["needs Lean"] += 1
            continue
        real = case["source"]["file"]
        with tempfile.TemporaryDirectory() as tmp:
            (pathlib.Path(tmp) / real).parent.mkdir(parents=True)
            (pathlib.Path(tmp) / real).write_bytes((path.parent / "test.lean").read_bytes())
            side = pc.run_side(spec, tmp, real, {real: Source(tmp, real)}, DeclIndex({}), False)
        if side["status"] == "flags":
            n["ok"] += 1
            n[f"ok ({what})"] = n.get(f"ok ({what})", 0) + 1
        else:
            n["FAIL"] += 1
            print(f"FAIL {cid} {path.parent.name}: its {what} found nothing "
                  f"({side['status']}{': ' + side.get('reason', '') if side.get('reason') else ''})")
    print(", ".join(f"{k}: {v}" for k, v in n.items()))
    return 1 if n["FAIL"] else 0


if __name__ == "__main__":
    sys.exit(main())
