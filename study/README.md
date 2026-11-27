# study/: Lean Review's copy of the convention study's programs

Lean Review runs the programs of a study of Mathlib's review conventions. These five files are a
copy of the study's, byte-identical when copied:

| File | In the study | Used by |
|---|---|---|
| `violation_mapping.json` | `3_coverage/violation_mapping.json` | `program_checks.py`, `tests/test_c289.py` |
| `cov.py` | `3_coverage/cov.py` | `program_checks.py`, `trial_edits.py` |
| `checks.py` | `3_coverage/checks.py` | `cov.py` (custom checks) |
| `ExportDecls.lean` | `3_coverage/lean/ExportDecls.lean` | `export_decls.py` (edits a temporary copy) |
| `conventions_sorted.json` | `1_bins/conventions_sorted.json` | `program_checks.py` (each convention's bin) |

Fixes to the programs are made here, not in the study, so Lean Review's flags can differ from the
study's numbers. Each change is listed below.

## Changes from the study

| File | Change | Changes the flags? |
|---|---|---|
| `ExportDecls.lean` | theorem bodies are recorded (`allowOpaque := true`), so checks that look inside a proof see it | yes: more flags (bin A) |
| `ExportDecls.lean` | `@[simp]` on a def counts as simp | yes: more flags |
| `violation_mapping.json` | C328: `iff'` (a trailing `'`) counts as an `_iff` name | yes: fewer wrong flags |
| `violation_mapping.json` | C299's header pattern reads a def name one way only (speed) | no (same results, checked) |
| `violation_mapping.json` | C174 B also runs on files outside `Mathlib/`, such as a downstream project | yes: runs outside Mathlib |
| `violation_mapping.json` | C737 B runs on every library file, not only `Mathlib/` ones: skips only `MathlibTest/`, `Archive/`, `Counterexamples/`, `scripts/`, `test/`, `tests/` | yes: runs outside Mathlib |
| `violation_mapping.json` | C301 A also flags `simpa only` and `simp_all only` | yes |
| `violation_mapping.json` | C304 B flags only `cond` applied to three arguments | yes |
| `violation_mapping.json` | C309 A also flags `⟨v.toParent, ...⟩` | yes |
| `violation_mapping.json` | C362 B skips syntax abbreviations `syntax foo := ...` | yes |
| `violation_mapping.json` | C394 B counts `$` only outside code spans | yes |
| `violation_mapping.json` | C402 B reads code and sees an `alias` on the next line | yes |
| `violation_mapping.json` | C406 B counts the docstring's column | yes |
| `violation_mapping.json` | C416 B skips `## Porting notes` headings | yes |
| `violation_mapping.json` | C465 A also flags `public noncomputable section` | yes |
| `violation_mapping.json` | C472 B counts syntax-like commands as declarations | yes |
| `violation_mapping.json` | C490 A also flags `@[init ...]` | yes |
| `violation_mapping.json` | C555 A also flags `{l : List α // l.length = n}` | yes |
| `violation_mapping.json` | C590 A also flags `@[instance]` declarations | yes |
| `violation_mapping.json` | C601 A flags every morphism class, e.g. `LinearMapClass` | yes |
| `violation_mapping.json` | C681 B skips declared names and later hand-named ones | yes |
| `violation_mapping.json` | C704 B: no bounded binders, no `∧` after `f x = y` | yes |
| `violation_mapping.json` | C729 A lists every import-only umbrella module | yes |
| `violation_mapping.json` | C735 duplicate imports see through `«...»` | yes |
| `violation_mapping.json` | C760 B skips a line holding only modifiers | yes |
