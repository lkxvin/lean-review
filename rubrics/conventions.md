# Mathlib conventions

The convention study sorted these conventions into bins by how they can be checked, and its
programs have already run on this file. The task list after this rubric gives you ONLY the work
the bins leave to an agent. Uses `request_changes`; never `block`.

- **Judge only what the task list asks.** Do not report any convention that is not in the task
  list: those are decided by a program or are out of scope.
- **Part 1 (candidate locations).** A program flagged the listed lines; its flags may be false.
  For each convention, decide which listed lines really violate it. Do not report lines that are
  not listed. A candidate written "the file as a whole" is a flag on the file, not on one line
  (for example the order of its imports): if the file violates the convention, name it as line 0.
- **Part 2 (review the rest).** Find violations of the convention anywhere in the file, except
  the lines already confirmed by a program.
- This code has not been through CI. A violation counts even if a linter would catch it.
- Read each convention as written; do not stretch it beyond what it says.

## Findings format

Give one finding per convention that has at least one violation. `line` is the first violating
line. `evidence` must start with the id, the part and every violating line, exactly like this:

`C26; part 1; lines 49, 52, 73`

then a short reason. In part 1, every listed line you do not name counts as a false flag.

## Verdict

- `request_changes` when you report at least one finding.
- `approve` when you report none.
