# lean/: the two Lean programs of Lean Review

Both are run with `lake env lean --run <program> ...` from the root of the reviewed project, so the
file's imports resolve; the reviewed module must be built first. Neither changes the project.

| File | Run by | What it does |
|---|---|---|
| `InfoFacts.lean` | `../info_checks.py` | re-checks one file with Lean's info tree on and prints one JSON fact per line: `local` (type of each `have`/`let`), `shadow`, `noop`, `numeral`, `rewrite` (what each `rw`/`simp` rewrite list holds), `by` (every `by` block, nested or not; from the parsed syntax), `field` |
| `TrialRunner.lean` | `../trial_edits.py --engine snapshot` | checks every trial edit of a file in one Lean process: loads the imports once, keeps the state before each command, and checks each edited copy from the state just before its edit |

The header comment of each file lists its output format. `TrialRunner.lean` is checked against the
older one-process-per-compile engine by `../tests/compare_trial_engines.py` (needs Lean).
