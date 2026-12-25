#!/usr/bin/env python3
"""Export the declarations of ONE compiled Lean module as decls.jsonl, for the study's `decl` programs.

Uses the convention study's own exporter, Lean Review's copy study/ExportDecls.lean,
with three changes made on a temporary copy (the study file is never edited):
  - `import Mathlib`                      ->  `import <module>`      (load the reviewed file)
  - keep declarations whose module starts with `Mathlib`  ->  ... starts with `<module>`
  - ext_types.tsv (theorem types for the "already exists upstream" checks C494, C731): the study
    lists theorems outside Mathlib; for one file, "upstream" is everything outside the reviewed
    module (Lean core, Std, Batteries, Mathlib, the rest of the project). Written next to decls.jsonl.
The output has the same format cov.py's `load_decls` reads. The module must already be built
(`lake build <module>`), so its compiled code exists.

Usage (inside WSL): python export_decls.py <repo> <file> <out decls.jsonl>
"""
import os
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
EXPORTER = HERE / "study" / "ExportDecls.lean"


def module_name(rel):
    """`MyProject/Basics/Foo.lean` -> `MyProject.Basics.Foo` (used by every script here that needs it)."""
    return rel.removesuffix(".lean").replace("/", ".")


def other_lean_files(repo, rel):
    """(path, text) of every .lean file of the repo except `rel`, `.lake` and `.git` left out.
    Skipped: the temporary `<file>_trial_*.lean` copies that trial_edits.py makes (another review of
    the same repo may be running), and a file that disappears before it is read."""
    for folder, subs, names in os.walk(repo):
        subs[:] = [s for s in subs if s not in (".lake", ".git")]
        for name in names:
            path = pathlib.Path(folder, name)
            r = path.relative_to(repo).as_posix()
            if not name.endswith(".lean") or "_trial_" in name or r == rel:
                continue
            try:
                yield r, path.read_text(encoding="utf-8", errors="replace")
            except FileNotFoundError:
                continue


def export(repo, rel, out, timeout=900):
    repo = pathlib.Path(repo).resolve()
    module = module_name(rel)
    src = EXPORTER.read_text()
    edits = [("import Mathlib\n", f"import {module}\n"),
             ("unless (`Mathlib).isPrefixOf mod do return none",
              f"unless (`{module}).isPrefixOf mod do return none"),
             ("unless (`Mathlib).isPrefixOf modNames[idx.toNat]! do",
              f"unless modNames[idx.toNat]! == `{module} do")]
    for old, new in edits:
        if src.count(old) != 1:
            raise RuntimeError(f"ExportDecls.lean changed; cannot find: {old!r}")
        src = src.replace(old, new)
    with tempfile.TemporaryDirectory(prefix="export-") as tmp:
        script = pathlib.Path(tmp) / "ExportDecls.lean"
        script.write_text(src)
        env = {**os.environ, "EXPORT_OUT": str(pathlib.Path(out).resolve()),
               "EXPORT_EXT": str(pathlib.Path(out).resolve().with_name("ext_types.tsv"))}
        r = subprocess.run(["lake", "env", "lean", str(script)], cwd=repo, env=env,
                           capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError(f"export failed: {(r.stdout + r.stderr)[-800:]}")
    return r.stdout.strip()


if __name__ == "__main__":
    print(export(*sys.argv[1:4]))
