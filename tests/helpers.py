"""Shared setup for the tests: import paths and small builders. No Lean, no AI."""
import json
import pathlib
import sys

LOCAL = pathlib.Path(__file__).resolve().parents[1]                       # lean-review/
STUDY = LOCAL / "study"                                                   # copy of the study's programs
for p in (LOCAL, STUDY):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))


def decl(name, kind, line, end_line, module="T", col=0, end_col=0, **extra):
    """One exported declaration, with the fields ExportDecls.lean writes that the checks read."""
    d = {"name": name, "kind": kind, "module": module, "line": line, "col": col,
         "end_line": end_line, "end_col": end_col, "instance": False, "simp": False,
         "private": False, "internal": False, "type_consts": [], "type_key": ""}
    d.update(extra)
    return d


def write_decls(path, decls):
    pathlib.Path(path).write_text("".join(json.dumps(d) + "\n" for d in decls), encoding="utf-8")
