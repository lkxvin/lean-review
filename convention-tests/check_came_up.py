#!/usr/bin/env python3
"""Came up, on the test cases: every "bad" case of a convention with a plain A search must have a
match, since a planted violation means the convention came up (see program_checks.is_pattern and
conventions_report.came_up).

Only the searches that read the text are run here, on each case's test.lean at its real Mathlib
path: free, no Lean, a few seconds. Searches that need declaration data (`decl`, or a union with
a `decl` part) need Lean; they are counted and left out.

Usage (from lean-review/): python3 convention-tests/check_came_up.py
Prints one line per FAIL and a summary; exit code 1 if any FAIL. Writes nothing.
"""
import json
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import program_checks as pc                                           # noqa: E402
from cov import DeclIndex, Source                                     # noqa: E402  (the study's)


def main():
    mapping = json.loads(pc.MAPPING.read_text())
    bins = {f"C{c['id']}": c["bin"] for c in json.loads(pc.SORTED.read_text())}
    n = {"ok": 0, "FAIL": 0, "needs Lean": 0, "good (no rule)": 0}
    for path in sorted(HERE.glob("C*/*/case.json")):
        case = json.loads(path.read_text())
        cid = case["convention"]
        spec = mapping.get(cid[1:], {}).get("A")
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
        else:
            n["FAIL"] += 1
            print(f"FAIL {cid} {path.parent.name}: its A search found nothing "
                  f"({side['status']}{': ' + side.get('reason', '') if side.get('reason') else ''})")
    print(", ".join(f"{k}: {v}" for k, v in n.items()))
    return 1 if n["FAIL"] else 0


if __name__ == "__main__":
    sys.exit(main())
