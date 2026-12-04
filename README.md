# Lean Review

In a terminal (Mac, Linux, or Ubuntu in WSL on Windows), paste these lines one at a time.

The first time only, download Lean Review into your home folder:

    cd ~
    git clone https://github.com/lkxvin/lean-review.git

Every time, go into its folder:

    cd ~/lean-review

and run:

    ./review.sh "PASTE PATHNAME HERE"

That's it. Replace PASTE PATHNAME HERE with the Lean file (or a folder of them) to review. It must
be inside a Lean project that uses Mathlib (a folder with `lakefile.lean` or `lakefile.toml`), for
example `"$HOME/my-project/MyProject/Basic.lean"` (one file) or `"$HOME/my-project/MyProject"` (every
file in it). On a Mac you can also right-click the file in Finder, hold the Option key, choose
"Copy … as Pathname", and paste it between the quotes. When it finishes, the last line is where
your report is.

To try it free (programs only, no AI, no cost; one file, no report), add `--free` after the path:

    ./review.sh "PASTE PATHNAME HERE" --free

To pick the Claude model (default `claude-opus-5-5`; a cheaper one is `claude-sonnet-5-5`), add
`--model` and its name after the path:

    ./review.sh "PASTE PATHNAME HERE" --model claude-sonnet-5-5

The AI step uses the account the `claude` command is logged in to (`claude`, then `/status` to see
it; `/login` to change it).

A folder of many files takes hours (a few minutes per file). Start it inside `tmux` so it keeps
running if the terminal closes (install it first if needed: `brew install tmux` on a Mac,
`sudo apt install tmux` on Ubuntu): type `tmux`, then the two lines above; to leave it running, press
Ctrl-b then d; to come back, `tmux attach`. If it stops, run the same `./review.sh` line again:
finished files are skipped.

Before the first run: `git`, Python 3 and Claude Code installed, and `claude` run once to log in.
Lean installs itself on the first run. To get the latest version later: `git pull` in this folder.

---

## More

Lean Review checks ONE Lean file in two ways. First, a correctness check: one AI call with
TauCeti's correctness rubric (`rubrics/correctness.md`), asking whether each statement and
definition means what it should (a proof can compile and still prove the wrong statement). Then
the 347 mechanical conventions of a study of Mathlib's conventions: the study's programs run
first (a copy of them is in `study/`), and a second AI call is asked only what the study's bins
leave to it. The two calls are separate: neither sees the other's answer, and the correctness
findings are not counted in any convention number.

This folder is self-contained: everything Lean Review needs to run is in it. From outside it needs
only the Lean project the file is in (any project with a `lakefile.lean` or `lakefile.toml` that
uses Mathlib), Python 3 and, for the AI step, the `claude` command, logged in. The Lean helper
files are compiled with the project's own Lean and Mathlib version, so a much older or newer one
than Mathlib `79d0395a18` may need changes.

`./review.sh` options, after the path: `--free` (one file, programs only, no AI, no cost: a test;
no report, the outputs' folder is printed) and `--model NAME` (the Claude model). What it does: finds
the Lean project by going up from the path to the first folder with a lakefile; the first time,
installs Lean's installer `elan` into `~/.elan` and downloads Mathlib's prebuilt files for that
project (`lake exe cache get`; again only if the project's `lake-manifest.json` changes; recorded in
`runs/mathlib_ready.txt`); then reviews the file (`review_file.py`) or every `.lean` file in the
folder (`run_all.sh`, skipping `.lake/`). A file that does not compile is not reviewed.

The scripts underneath, from this folder:

    python3 review_file.py <repo> <file>            # one file, two Claude calls
    python3 review_file.py <repo> <file> --no-ai    # programs only, free
    ./run_all.sh <folders or files in the repo>     # many files, one at a time, with the AI
    ./setup.sh                                      # one-time setup for a Lean project at ../lean-project
    python3 tests/run.py                            # unit tests, no Lean
    python3 tests/programs/excerpts/run_tests.py     # per-convention Mathlib test cases, needs Lean

`run_all.sh` can be stopped and rerun with the same command: a file whose folder in `reports/`
holds a finished review is skipped, so failed files are retried, and deleting (or moving away) a
file's report folders makes it run again. A file reviewed only by an older version of Lean Review
is skipped too and counted at the start; `./run_all.sh --redo-old MyProject` reviews those again
(each review is an AI call). `runs/done.tsv` lists finished reviews as a record; it is not read.
It stops after 3 failures in a row. A file that does not compile is
not reviewed (no AI call): it is listed in `runs/not_compiled.tsv`, is not counted as a failure,
and is checked again on the next run. Its repo is `../lean-project` unless `LEAN_PROJECT=...` is set
(`review.sh` sets it); `MODEL=...` picks the model.

Reports go to `reports/<file>_<date>[_n]/`; the report is `conventions.md` in that folder (the
correctness check is its first section; its Summary also says, per bin, how many conventions came
up in the file: see "Came up" below, and how many lines the programs flagged and what the AI
made of them), with the same results in `results.json` for programs to read (layout: `RESULTS_LAYOUT` in
`conventions_report.py`), which also holds the file's size (lines, code lines, declarations), a
fingerprint of it, and the Lean and Mathlib versions it was reviewed at. A report quotes the reviewed file, so it is as private as that file.

`results/` holds the results only, in the reviewed repo's folders: for each reviewed file a folder
named after it with its `conventions.md` and `results.json`, named after the file
(`MyProject/Basics/Foo.lean` -> `results/MyProject/Basics/Foo/Foo.md` and `Foo.json`). They are copies of the report's two files, made when
both AI calls succeeded; a newer review of the same file replaces them. Like `reports/`, it is
private and not in git.

## Came up

A convention **came up** in a file if the file contains what the convention is about, whether or
not it breaks it. It is decided by the programs only, with no AI:

- **yes** if the convention is violated, any of its programs flagged a place, or its search
  matched;
- **no** if its search ran and matched nothing;
- **unknown** otherwise.

A convention's search is its **trigger** if it has one, or else its plain A search.

A trigger (`triggers.json`) is one search per convention for the situation the convention governs,
written broad: when in doubt, the broader search. C116 "Avoid `erw`" governs rewriting, so its
trigger is any rewrite (`rw`, `erw`, `rwa`, …), not only `erw`. Triggers use the same kinds of
search as the study's programs. Every counted convention has one: 323 (36 in bin 1, 96 in A,
120 in B, 71 in C; `tests/triggers/test_triggers.py`: each fires on one made-up file and stays quiet on
another). In bins A and C a trigger contains the convention's plain A search (below) when it has
one, and in bin B its B program when that is a plain search (B flags only real violations), so it
matches at least where that search does. A trigger with a declaration part needs the declaration
export; if the export fails, the trigger does not run.

A plain A search is a convention's A program from the study when that program is a word,
pattern, declaration or attribute search (or a union of these): it flags every match, not only
bad ones, so a match means the file contains what the convention is about (C9: the word
`unfold`). 145 conventions, all in bins A and C, have one; now that the counted ones all have a
trigger, it is used only where a trigger is missing. For conventions with neither a trigger
nor a plain A search, a pass says nothing about whether the convention came up, so they are "yes"
or "unknown". The matches are saved in `program_checks.json` (`trigger_lines`, and
`a_pattern_lines` before any later step adds or removes flags).

## What is here

| File | Step | What it does |
|---|---|---|
| `review.sh` | all | the one command: finds the Lean project from a pasted path, sets up Lean and Mathlib the first time, runs `review_file.py` (a file) or `run_all.sh` (a folder) |
| `review_file.py` | all | the driver: `lake build`, workspace, the correctness call, the steps below, the conventions call, the report folder |
| `export_decls.py` | programs | exports the file's declarations with the study's `ExportDecls.lean` (and `ext_types.tsv`); also holds `module_name` |
| `trial_edits.py` | programs | edits a copy and recompiles, for 35 conventions; engine `lean/TrialRunner.lean` |
| `lean_linters.py` | programs | compiles with extra linters on and runs `#lint`; maps warnings to conventions |
| `info_checks.py` | programs | facts from Lean's info tree and syntax (`lean/InfoFacts.lean`) plus three text checks; "refine" (C26, C166, C98, C38, C201), "exact" (C36) and "confirm" (C261) |
| `program_checks.py` | programs | runs the study's programs for every bin and merges in the four results above |
| `ai_tasks.py` | bins | applies the bin definitions: what goes to the AI (Part 1 flagged lines, Part 2 whole file) and what does not |
| `ai_review.py` | AI | one Claude call with one rubric (`--rubric conventions` or `correctness`): builds the prompt, runs `claude` with read-only tools, keeps the answer (`logs/conventions.json`, `logs/correctness.json`) |
| `rubrics/_common.md` | AI | the shared review protocol, adapted from TauCeti's (see below); put in front of the rubric |
| `rubrics/conventions.md` | AI | what the AI is told: the conventions rubric and its findings format |
| `rubrics/correctness.md` | AI | TauCeti's correctness rubric, edited for one file (see below) |
| `rubrics/references/conventions-tasks.md` | AI | placeholder; each run replaces it with the task list from `ai_tasks.py` |
| `triggers.json` | came up | one search per convention for the situation it governs (see "Came up") |
| `conventions_report.py` | report | writes `conventions.md` and `results.json` from the program results and the AI's answers |

Folders: [`lean/`](lean/README.md) (the two Lean programs), [`tests/`](tests/README.md) (all tests: unit tests,
the triggers' tests, and [`tests/programs/excerpts/`](tests/programs/excerpts/README.md), per-convention
Mathlib test cases; they compile with a Lean project that uses Mathlib `79d0395a18`:
`../lean-project`, or the folder `LEAN_PROJECT=...` names).

## Credits

- **TauCeti.** The AI step started inside TauCeti's reviewer (TauCetiReview, Apache-2.0);
  `ai_review.py` now sends the same prompt with the same `claude` options without running any
  TauCeti code. `rubrics/_common.md` is TauCeti's shared protocol (upstream `69d02fa`), with the
  parts that work against a one-file conventions review removed: the compatibility policy
  (Mathlib's C280, C402, C454, C532 ask for the deprecated aliases it forbids), "do not file taste
  preferences" and "do not re-report what CI enforces", the PR description, contested findings,
  "when unsure, omit it" and "a short review with three real findings beats a long one"; "PR"
  became "the file". `rubrics/correctness.md` is TauCeti's correctness rubric (last changed
  upstream in `31ec848`), with its pull-request wording made to fit one file in a repo: "in this
  PR or already on `main`" became "in this file or elsewhere in the repo", "require the witness or
  consumer in the same PR" became "ask for the witness or consumer to be added", "If the PR needs"
  became "If the file needs", "the scope agent's job, not yours" became "not your concern" (there
  is no scope agent here), and "every new statement and definition" became "every statement and
  definition in the file".
- **The convention study.** The conventions, their bins and their programs come from a study of
  Mathlib's review conventions; Lean Review has its own copy in [`study/`](study/README.md), with
  its changes listed there.

## How unclear points of the rubric are handled

- **Bin C, B flags a line A does not.** B's flags are sure violations and A should flag every
  violation, so one of the two programs is wrong there. The line counts as violated (trusting B)
  and the report lists it under "(C) programs disagree" (`conventions_report.py`).
- **A "location" is a line.** Bin C removes B's locations from A's list by line number
  (`ai_tasks.py`), so A's other flags on a line B already confirmed are not sent to the AI.
  Results are counted per line and that line is already violated, so no result depends on it.
- **An (A) pass is reported "satisfied".** The rubric says "satisfied or not applicable". A pass
  does not say which (C289: a file whose binders all have types, or one with no binders), and
  telling them apart would need a new program for each of the 176 A and C conventions. Neither is a
  violation, so the report keeps "satisfied" and its header quotes the rubric.
- **The 60 s limit is per convention for the study's programs only** (`program_checks.py`
  `TIME_LIMIT`). The Lean steps compile the file once for many conventions together (trial edits
  serve 35), so they keep limits per step: `lake build` 3600 s, declaration export, Lean linters
  and info tree 900 s each, each trial-edit compile 600 s. A step that runs out of time leaves its
  conventions "timed out" or "not run" in the report, never "pass".
- **Judged by Mathlib's standard, not the repo's build options.** The Lean steps run
  `lake env lean`, which does not apply a lakefile's `moreLeanArgs` (for example
  `-Dwarn.sorry=false`). So a `sorry` counts under C291 ("no placeholders") and also under C287
  ("lint-clean", every warning), as a Mathlib reviewer would see it.
- **Only files that compile enter Lean Review.** `review_file.py` builds the file's module first;
  if that fails (or passes `--build-time-limit`), it prints the build's last lines and stops with
  exit code 3, before any copy, program or AI call, and makes no report folder.
- **File paths and names are reported apart.** C725 (file names), C737 (`#eval`/`#check` in
  library files) and C749 (umbrella files) judge where a file is or what it is called, which a
  project follows only once its files are named and placed as in Mathlib. Their programs still
  run, and the report lists the results under the summary ("After the renaming"), not counted and
  never given to the AI (`ai_tasks.py` `AFTER_RENAMING`).

## License

Apache License 2.0 ([`LICENSE`](LICENSE)). It includes Mathlib excerpts (tests/programs/excerpts/) and
TauCeti's review protocol (rubrics/_common.md), both Apache-2.0; see [`NOTICE`](NOTICE).
