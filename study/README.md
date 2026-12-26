# study/: Lean Review's copy of the convention study's programs

Lean Review runs the programs of a study of Mathlib's review conventions. These five files are a
copy of the study's, byte-identical when copied:

| File | In the study | Used by |
|---|---|---|
| `violation_mapping.json` | `3_coverage/violation_mapping.json` | `program_checks.py`, `tests/programs/test_programs.py` |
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
| `violation_mapping.json` | C250: the `^` of the notation `ℝ^n` is not an operator without spaces | yes: fewer wrong flags |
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
| `violation_mapping.json` | C333 skips names made by notation/syntax commands | yes |
| `violation_mapping.json` | C333 also checks abbrev and opaque names | yes |
| `violation_mapping.json` | C345 skips of_/iff_ names and Injective-left iffs | yes |
| `violation_mapping.json` | C345 reads names ending in primes | yes |
| `checks.py` | C60 also flags a first step 'refine/exact/apply fun' and introv | yes |
| `violation_mapping.json` | C328 looks for iff only before the first of_ | yes |
| `violation_mapping.json` | C64 also flags a by block opening an argument | yes |
| `checks.py` | C409 counts an inline usage span as an example | yes |
| `violation_mapping.json` | C409 counts an inline usage span as an example | yes |
| `checks.py` | C410 accepts a heading that contains the word Notation | yes |
| `violation_mapping.json` | C410 accepts a heading that contains the word Notation | yes |
| `checks.py` | C471 also sees capitalised qualified names (Set.Icc) | yes |
| `cov.py` | decl programs can also read nested declarations; C347 uses it | yes |
| `violation_mapping.json` | decl programs can also read nested declarations; C347 uses it | yes |
| `checks.py` | C752 allows a block of aliases after a to_dual original | yes |
| `violation_mapping.json` | C84 A also flags 1 ≤ n on naturals | yes |
| `violation_mapping.json` | C165 B needs ¬ on the left side too | yes |
| `violation_mapping.json` | C236 A also reads nontrivial in the declaration text | yes |
| `violation_mapping.json` | C240 A also flags one-line by simp proofs | yes |
| `violation_mapping.json` | C254 A reads the ASCII spelling forall | yes |
| `violation_mapping.json` | C346 A wants exists_ at the start of the last name part | yes |
| `violation_mapping.json` | C352 B needs the bare ≃ and reads the name's last part | yes |
| `violation_mapping.json` | C370 A also sees alias _root_ and attribute names | yes |
| `violation_mapping.json` | C371 A reads eq followed by a prime | yes |
| `violation_mapping.json` | C372 B flags only theorems that conclude with the motive | yes |
| `violation_mapping.json` | C381 B flags only declarations written with def/structure/class | yes |
| `violation_mapping.json` | C398 B flags only declarations written with def/abbrev/opaque | yes |
| `violation_mapping.json` | C464 A reads a command after open … in | yes |
| `violation_mapping.json` | C507 B needs an equality of propositions | yes |
| `violation_mapping.json` | C526 A also flags unique existence written out | yes |
| `violation_mapping.json` | C595 A also flags a plain Coe into a function type | yes |
| `violation_mapping.json` | C618 B skips the Classical and Quotient namespaces | yes |
| `violation_mapping.json` | C667 A knows MacroM and a few more monads | yes |
| `violation_mapping.json` | C325 also reads names given in to_additive/to_dual | yes |
| `cov.py` | decl filter key adjacent_comment; C405 B uses it | yes |
| `violation_mapping.json` | decl filter key adjacent_comment; C405 B uses it | yes |
| `cov.py` | decl filter key untyped_signature; C660 uses it | yes |
| `violation_mapping.json` | decl filter key untyped_signature; C660 uses it | yes |
| `ExportDecls.lean` | four new fields per declaration; cov.py filter keys for them | yes |
| `cov.py` | four new fields per declaration; cov.py filter keys for them | yes |
| `violation_mapping.json` | C432 reads whether the type is a proposition from Lean | yes |
| `violation_mapping.json` | C329 B reads Prop-valuedness from the compiled type | yes |
| `violation_mapping.json` | C543 A also sees subtype binders inside the statement | yes |
| `violation_mapping.json` | C539 A also flags equalities of objects of concrete categories | yes |
| `violation_mapping.json` | C38 A also flags simpa/simp_all only, and `simp`/`only` across a line break | yes |
| `violation_mapping.json` | C66 A finds `partial` and `def` on different lines | yes |
| `violation_mapping.json` | C81 A also flags of_decide_eq_true/false and native_decide | yes |
| `violation_mapping.json` | C82 A also flags specialize, simp_all and contrapose | yes |
| `violation_mapping.json` | C85 A reads a `have` type that continues on later lines | yes |
| `violation_mapping.json` | C94 A finds `simp` and `only` across a line break | yes |
| `violation_mapping.json` | C98 A flags generated equation lemma names (foo.eq_def, foo.eq_1) at the name | yes |
| `violation_mapping.json` | C105 full reads a `simp` call over several lines before `exact` | yes |
| `violation_mapping.json` | C115 B flags the `nolint` line, not the line above; same-line comment counts | yes |
| `violation_mapping.json` | C124 A reads a simp list and `at *` across line breaks | yes |
| `violation_mapping.json` | C126 full finds `at*` and `at` / `*` split by a line break | yes |
| `violation_mapping.json` | C159 B skips binder predicates (∀ ε > 0) and non-comparison `>`/`≥` | yes |
| `violation_mapping.json` | C161 B skips `simp? ... says`; also flags simpa?/simp_all?/dsimp? tactics | yes |
| `violation_mapping.json` | C175 B and C180 B skip test folders (MathlibTest/, test/, tests/) | yes |
| `violation_mapping.json` | C177 full allows comment lines between rw calls and rw lists over several lines | yes |
| `violation_mapping.json` | C183 full flags `have` of an equivalence, embedding, iso or bundled map | yes |
| `violation_mapping.json` | C186 A and C222 full flag `decide +native` (native_decide as a decide option) | yes |
| `violation_mapping.json` | C187 A flags `rw (transparency := .default)`, erw written out | yes |
| `violation_mapping.json` | C190 full finds `intro h; rcases h ...` on one line; target must be the name alone | yes |
| `violation_mapping.json` | C192 A also flags rotate_left/right, pick_goal, on_goal, any_goals | yes |
| `violation_mapping.json` | C198 A flags `induction h with \| intro ...` (cases on ∧/∃/∨ by induction) | yes |
| `violation_mapping.json` | C207 B looks past comment lines and `... in` chains for #guard_msgs | yes |
| `violation_mapping.json` | C221 A flags `rcases em (x = y)` without an rfl pattern | yes |
| `violation_mapping.json` | C230 A reads `obtain h : x = t` (and suffices/replace) like `have` | yes |
| `violation_mapping.json` | C242 A flags pattern-matching `fun \| ⟨a, b⟩ => ...` and `fun x ⟨a, b⟩ ↦ ...` | yes |
| `violation_mapping.json` | C247 B skips indented commands inside a command quotation | yes |
| `violation_mapping.json` | C250 B no longer reads a blanked inline comment as manual alignment | yes |
| `violation_mapping.json` | C251 B skips untyped binders `(α)` in signatures and after fun/∀/∃ | yes |
| `violation_mapping.json` | C257 B skips `set_option maxHeartbeats 0` inside a syntax quotation | yes |
| `violation_mapping.json` | C259 full finds `fun ... =>` with the `=>` up to two lines below | yes |
| `violation_mapping.json` | C267 B skips a line that relates a raw cast to another coercion function | yes |
| `violation_mapping.json` | C273 B skips `∀ x, x ∈ F ↔ ...`; flags the written-out binder `∀ (x) (_ : x ∈ s)` | yes |
| `violation_mapping.json` | C276 B skips `Type _` inside a Qq pattern or quotation on the same line | yes |
| `violation_mapping.json` | C277 A skips comment lines around the first tactic of a multiline `by` | yes |
| `violation_mapping.json` | C285 B skips `--` lines inside doc comments; reads a commented-out declaration over several lines | yes |
| `violation_mapping.json` | C297 A also flags `GE.ge` / `GT.gt` written as functions | yes |
| `violation_mapping.json` | C298 full reads the pipeline projection `x \|>.2` | yes |
| `violation_mapping.json` | C139 A finds a one-lemma `simp only` split over lines | yes |
| `violation_mapping.json` | C210 A and B skip comment lines between by_contra/by_cases and push_neg | yes |
| `violation_mapping.json` | C217 A also reads `_ ≥ 0` and `_ > 0` | yes |
| `violation_mapping.json` | C479 B skips `meta section` and file-wide sections | yes |
| `cov.py` | C68 also flags a line of only spaces inside a proof | yes |
| `violation_mapping.json` | C68 also flags a line of only spaces inside a proof | yes |
| `cov.py` | C743 B flags each import Init line of a non-prelude file | yes |
| `violation_mapping.json` | C743 B flags each import Init line of a non-prelude file | yes |
| `checks.py` | C681 B skips inst names the file declares by hand anywhere | yes |
| `violation_mapping.json` | C681 B skips inst names the file declares by hand anywhere | yes |
| `checks.py` | C281 counts the blank lines between two declarations | yes |
| `violation_mapping.json` | C281 counts the blank lines between two declarations | yes |
| `checks.py` | C318 A also flags a theorem whose proof only calls another declaration | yes |
| `violation_mapping.json` | C318 A also flags a theorem whose proof only calls another declaration | yes |
