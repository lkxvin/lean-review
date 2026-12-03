# tests/: all of Lean Review's tests

    python3 tests/run.py                          # from lean-review/; every unit test; no Lean, no AI, under a second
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
│   ├── test_*.py             unit tests, made-up inputs (table below)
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
| `test_step_finished.py` | a Lean step's "no warnings" counts as "pass" only if the step finished (`lean_linters`, `info_checks`, `review_file`) |

## Unit tests of conventions' programs (tests/programs/)

| File | What it tests |
|---|---|
| `test_c26_refine.py` | C26: `info_checks.sort_facts` and `program_checks.apply_refine` |
| `test_rewrite_refine.py` | C166, C98, C38: which `rw`/`simp` steps `sort_facts` allows to be removed |
| `test_c36.py` | C36: `info_checks.nested_by`, and that it gives nothing when Lean and the text disagree |
| `test_c107.py` | C107: which Batteries simpNF reports say a left-hand side simplifies (`lean_linters.lhs_simplifies`) |
| `test_c201.py` | C201: `sort_facts` removes an arithmetic-tactic flag only when Lean shows a goal not over ℕ or ℤ |
| `test_c205.py` | C205: `sort_facts` flags the last step on a concrete numeral goal, except a written `norm_num` |
| `test_c261.py` | C261: `info_checks.redundant_qualifiers`, which lines' "drop X." trial edits Lean confirms |
| `test_c283.py` | C283: `sort_facts` flags a numeral typed ℕ by default, but not an exponent (after `^`) |
| `test_c60.py` | C60: the study's `checks.proof_starts_with_intro`, and that its flags stay within the old regex |
| `test_c289.py` | C289: the study's `checks.untyped_binders`, and that its flags stay within the old regex |
| `test_c471.py` | C471: the study's `checks.manual_namespace_prefix` |
| `test_c623.py` | C623: `program_checks.bare_public_defs` |

The Mathlib test cases (good and bad excerpts; known misses fail on purpose, so not run by
`run.py`): see [`programs/excerpts/README.md`](programs/excerpts/README.md).

## Not a unit test

    python3 tests/compare_trial_engines.py <repo> <file>

needs Lean (about two minutes): runs the two trial-edit engines on a real file and compares
pass/fail and flags. Run it after any change to `trial_edits.py` or `lean/TrialRunner.lean`.
