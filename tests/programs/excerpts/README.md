# tests/programs/excerpts/: Mathlib test cases for each convention's program

Each convention's program is run on small Lean files whose answer is known: a real Mathlib excerpt
left unchanged (good) and the same excerpt with one planted violation (bad). The label comes from
how a case is built, so grading is automatic.

    python3 tests/programs/excerpts/make_cases.py   # from lean-review/; (re)makes every case, compile-checks the edits
    python3 tests/programs/excerpts/run_tests.py    # runs each program on each case; writes results.csv and results.xlsx

The triggers are checked on these cases by `tests/triggers/check_came_up.py` (every bad case's
trigger fires; no Lean, a few seconds).

## Layout

```
tests/programs/excerpts/
├── README.md
├── make_cases.py        the table CASES (bin 1 rows) and the code that builds the folders
├── rows/*.json          rows for bin A and bin B conventions (same keys as CASES)
├── run_tests.py         runs the programs, grades them, writes results.csv / results.xlsx
├── results.csv          one row per case, written by run_tests.py (same table as results.xlsx)
├── results.xlsx
└── C116/                one folder per convention
    ├── good_1/          level 1 (easy): the Mathlib excerpt unchanged
    │   ├── test.lean    the text the program reads
    │   └── case.json    what is checked, Mathlib source, edit, expected flags
    └── bad_1/           level 1: the same excerpt with one edit that breaks only this convention
```

- `test.lean` is the excerpt only (no imports), so it does not compile on its own. The text-only
  programs do not need it to.
- Each bad edit is checked by compiling the whole Mathlib file with the edit (`lake env lean`, run
  in a Lean project that uses Mathlib: `lean-project` next to `lean-review/`, or the folder
  `LEAN_PROJECT=...` names); `edit_compiles` in `case.json` records the result.
- Mathlib: commit `79d0395a18` (that project must use this one).
- Conventions whose program needs Lean (`lean=True` rows): `test.lean` is the Mathlib file from
  line 1 to the end of the excerpt, so it compiles on its own (both good and bad are compiled).
  Only flags on the excerpt's lines (`graded_lines`) are graded; the Lean result is saved as
  `info_checks.json` in the case folder and reused while `test.lean` is unchanged.
- Programs that read declaration data (the study's `decl` programs): `test.lean` is compiled as the
  module `test` and the study's exporter (`export_decls.py`) lists its declarations, as a review
  does for a reviewed file; saved as `decls.json` in the case folder. These programs flag a
  declaration at its first line, which Lean counts from the doc comment or `@[...]` above it, so
  the expected range is the whole declaration.
- The review's program step (`program_checks.py`) reads `test.lean` under the case's real Mathlib
  path (`case.json` `source.file`), beside an empty sibling folder when Mathlib has one, so the
  programs that judge a file's path or name (C737, C749, C725) see what a review would. Everything before it still compiles `test.lean` as the module `test`.
- Trial-edit programs (C173, C204, C235, C300, C568): `trial_edits.py` runs on `test.lean` as a review
  runs it on a reviewed file (each candidate place edited on its own, kept if Lean still compiles);
  saved as `trial_edits.json` in the case folder. A flag is on the line of the edited place.

- Bin A and bin B conventions (study bins 2 and 3): the program is run as a review runs it: the
  review's four Lean steps (declaration export, trial edits, Lean linters, info tree) on
  `test.lean`, then `program_checks.py` with all their outputs; the convention's A or B result is
  read from that. Saved as `programs.json` in the case folder.
- Lean runs share 3 slots across all processes running these scripts (memory; speed only).

## Levels

Level 1 (easy) is the plain violation. Level 2 (trickier) is the same convention's violation in a
less plain form (another spelling, a line break or comment inside it, another kind of
declaration, ...); level 3 (trickiest) is not built yet.

Level 2 for bins A and B:
- `bad_2`: the trickier violation is planted, in this order of preference, in
  1. the level 1 excerpt, when the trickier form fits and compiles there;
  2. else a longer excerpt of the same Mathlib file;
  3. else an excerpt of another file.
  `case.json` records the choice (`excerpt`) and why the earlier choices did not work; the results'
  `edit` column ends with `[excerpt: ...]`. With choice 1 the only difference from `bad_1` is how
  the violation is written.
- `good_2`: its own unchanged Mathlib excerpt with a near miss (code that looks like the violation
  but is not one); `case.json` records it (`near_miss`), and so does the results' `edit` column.
  When no near miss was found there is no `good_2`.

Level 2 for bin C: the same excerpt rule and near-miss `good_2`. `bad_2` is a
trickier form of the B program's own kind, so both programs should flag it (one answer key for
both rows, as at level 1); for the 11 conventions with no B program, a trickier form of A's kind.

Bin 1's level 2 cases are one excerpt each, good unchanged and bad edited, mostly not the level 1
excerpt.

## Grading

Fully mechanical (bin 1): each planted violation ([first, last] lines in `bad_1/test.lean`; [0, 0] =
the whole file) must hold exactly one flag, and no flag may be outside them. Good cases: no flags.

Bin A (must not miss, may over-flag), finding only: a bad case is ok if each planted violation holds
at least one flag. Any other flag, and any flag on a good case, is `to judge` (yellow): the AI judge
(not built yet; it costs AI runs) decides whether it is a real violation. A flag on the whole file
(line 0) counts as holding every planted violation of a bad case, since in a review it sends the
whole file to the AI.

Bin B (must not false-alarm, may miss): a good case is ok with no flag; a bad case is ok if each
planted violation holds a flag and no flag is elsewhere in the excerpt.

The `slot` column says which: `full` (bin 1), `A`, `B`. Bin C (study bin 4) has two rows per case,
`C (A)` and `C (B)`, each graded by its own rule above.

In `results.xlsx` / `results.csv`, the line columns hold line numbers in that case's `test.lean`, not
counts. `expected_lines`: `3` (that line), `2-3` (a range that must hold one flag), `whole file`, or
blank (no flag expected). `flagged_lines`: one number per flag the program gave. For text-only cases
`test.lean` is the excerpt, so line 1 is the excerpt's first line (the `edit` column gives the Mathlib
line too); for Lean cases `test.lean` starts at Mathlib's line 1, so the numbers are Mathlib's.
`flagged_outside_excerpt` (Lean cases): flags on Mathlib lines before the excerpt, not graded.

## Hand-off to the AI (what the scripts give the AI, without calling it)

For every bin A/B case, the run also makes what a review would give the AI, with the review's own
code and without calling it: `ai_tasks.py` (the task list), the file with every line numbered
and `ai_review.py --prompt-only` (the prompt). Then it reads the prompt back.

- `told_ai`: what the prompt says about the case's convention. `Part 1: 25` = judge line 25 only
  (bin A); `Part 2, confirmed 387` = review the whole file, line 387 already confirmed by the
  program (bin B); `not sent` = the AI is not asked (e.g. bin A with no flag: satisfied);
  `never (bin 1)`.
- `handoff`: `ok` when the whole prompt follows the rubric's rules (quoted in `ai_tasks.py`):
  - **for every convention in the file:** bin 1 and "not applicable" conventions are not sent;
    bin A sends exactly the A program's flagged lines (none: not sent); bin B always goes to
    Part 2 with exactly the B program's flags as "already confirmed";
  - **the file:** the file in the prompt, read back line by line, holds every line of `test.lean`
    in order, numbered 1, 2, 3, ..., so the line numbers in the task list point at the right
    lines.

  Otherwise it lists the problems. The checker was tested by planting mistakes (a dropped line, a
  bin 1 convention sent, a bin B convention missing, a misnumbered line): each was reported.

## Coverage

324 conventions have test cases: bin 1, bin A (study bin 2), bin B (study bin 3) and bin C (study
bin 4), each at level 1 and, where a trickier form exists, level 2. `run_tests.py` prints and saves
the current results; a FAIL is a program that breaks its bin's guarantee on that case.

## Bin 1 conventions with programs added here

The study left 8 bin 1 slots `unsupported`. Lean Review adds programs for C263 (`info_checks.py`,
Lean info tree; a destructuring pattern that mixes data and proofs is fine), C770 (`info_checks.py`,
Lean info tree; a `Sort u` that may be a proposition or a type is not flagged), C598
(`info_checks.py`, Lean info tree; classes that are propositions, like `Nonempty α`, are not
flagged) and C609 (`info_checks.py`, Lean declaration data: each parent's field names) and C101 (`trial_edits.py`:
remove the lemma's `@[simp]` and check whether `simp` still proves it) and C235 (`trial_edits.py`:
`induction` -> `cases`, check whether the proof still compiles). C722 has a program
(`info_checks.py`: a module used but not imported directly) and no cases here: Mathlib itself relies on
transitive imports, so plain Mathlib excerpts cannot be good cases. Not covered: C747 (import notation
providers before use; a violation never compiles), C134 (Lean itself refuses a `@[norm_cast]` lemma
without a coercion) and C730 (`#align` no longer exists, so a violation never compiles).

C693, C723 and C732 run `lake shake`, which needs a project, not a single file: `run_tests.py` puts a
compiled copy of test.lean in a small project of its own (`info_checks.py --shake-in`). C107 is a text
program plus a Lean linter, as in a review, so its cases are Lean cases.
C14 and C486 may flag a declaration used more than once when Lean records only some of its uses
(`f.map_lfp.symm`): bin A programs flag in doubt, and the AI decides.

Declaration-data programs, what level 1 does not test (the study's own `approx` notes): C369 only
checks the trailing `_`, not names that differ only by case; C605 flags an instance once, not each
`let`. C299 and C660 overlap: a public `def` without a result type breaks both.
Trial edits: C568's trial flags any instance binder whose removal still compiles, so also one that
is not used at all, not only one implied by the others (the bad_1 binder `[Nonempty α]` is both).
C173 and C204 overlap: an `apply` that `exact` can replace breaks both.

Labels (that each edit breaks the convention, and only it) were written with an AI from the
convention's text. Level 1 excerpts were picked knowing each program's pattern, so level 1 shows the
plain case is caught, not that every violation is.
