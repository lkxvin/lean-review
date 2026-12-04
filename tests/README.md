# tests/: all of Lean Review's tests

    python3 tests/run.py                          # from lean-review/; every unit test; no Lean, no AI, about 10 seconds
    python3 tests/triggers/check_came_up.py       # each Mathlib bad case's trigger fires; no Lean, a few seconds
    python3 tests/programs/excerpts/run_tests.py   # each program on each Mathlib case; needs Lean, 2-3 hours

```
tests/
├── README.md
├── run.py                    runs every test_*.py here, in programs/ and in triggers/
├── helpers.py                import paths and small builders shared by the tests
├── test_*.py                 unit tests of parts of Lean Review that are not one convention (table below)
├── compare_trial_engines.py  not a unit test (needs Lean, about two minutes; see the end)
├── programs/                 tests of the conventions' programs
│   ├── test_programs.py      unit test: every program on its made-up examples (below)
│   ├── program_examples.json those examples: for every program, a bad one and a good one or more
│   └── excerpts/             good/bad excerpts of real Mathlib files: see excerpts/README.md
└── triggers/                 tests of the triggers (triggers.json)
    ├── test_triggers.py      unit test: every trigger fires on one made-up file and stays quiet on another
    ├── trigger_examples.json those made-up files (or declarations), one pair per trigger
    └── check_came_up.py      on the Mathlib cases in programs/excerpts/: every bad case's trigger fires
```

Each unit test builds a small made-up input and checks one program's flags or one rule.

## Unit tests of parts of Lean Review (tests/)

| File | What it tests |
|---|---|
| `test_batching.py` | `trial_edits.py`: which edits may be compiled together, and how a batch result is read |
| `test_trial_manifest.py` | `trial_edits.py`: the manifest given to `TrialRunner.lean` (byte offsets) |
| `test_came_up.py` | "came up": the rule (`conventions_report.came_up`), which A programs are plain searches (`program_checks.is_pattern`), and that a search's matches are saved before a Lean refinement removes flags |
| `test_correctness.py` | the correctness check: its prompt (`ai_review.build_prompt`) and how the report reads its answer (`conventions_report.correctness`) |
| `test_file_and_flags.py` | the report's file size and versions (`review_file.file_info`), its flag counts per bin (`conventions_report.flag_counts`), and where `results/` keeps a file's copies (`review_file.copy_to_results`) |
| `test_review_status.py` | `review_status.py`: which files `run_all.sh` still has to review, read from (made-up) report folders |
| `test_step_finished.py` | a Lean step's "no warnings" counts as "pass" only if the step finished (`lean_linters`, `info_checks`, `review_file`) |

## Unit test of the conventions' programs (tests/programs/)

`test_programs.py` runs every program the review runs (bin 1 `full`, A, B; bin C has A and B;
all 347 conventions `program_checks.py` runs) on made-up examples in `program_examples.json`:
365 programs, 1,131 examples. Each example is a small Lean file plus any made-up Lean output the
program needs (declarations, info-tree facts, linter warnings, `#lint` output, which trial edits
still compile), and the exact lines the program must flag. It is run as a review runs a file:
the review's own code, with only the Lean calls replaced by the example's made-up output.

| Test | What it checks |
|---|---|
| `test_examples` | each example flags exactly its lines (and, where given, exact columns) |
| `test_each_program_has_a_bad_and_a_good_example` | each program has an example where it flags and one where it does not |
| `test_every_program_has_examples` | every program has examples; the 53 slots with no program (`ai_only`, judged by the AI alone) are marked "unsupported" by the review |
| `TestSteps` | steps inside a program that flagged lines cannot show: `info_checks.sort_facts` (C26, C166/C98/C38, C201, C283), `program_checks.apply_refine`, `info_checks.redundant_qualifiers` (C261), `info_checks.nested_by` (C36), `lean_linters.lhs_simplifies` (C107), and that the study's checks for C60 and C289 flag nothing outside the regex they replaced |

The Mathlib test cases (good and bad excerpts; known misses fail on purpose, so not run by
`run.py`): see [`programs/excerpts/README.md`](programs/excerpts/README.md).

## Not a unit test

    python3 tests/compare_trial_engines.py <repo> <file>

needs Lean (about two minutes): runs the two trial-edit engines on a real file and compares
pass/fail and flags. Run it after any change to `trial_edits.py` or `lean/TrialRunner.lean`.
