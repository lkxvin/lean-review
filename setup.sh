#!/usr/bin/env bash
# One-time setup for Lean Review on a new machine (Linux or Mac). Safe to run again.
#
#   cd lean-review && ./setup.sh
#
# What it does, in order:
#   1. checks that git, python3 (3.9 or newer) and curl are installed;
#   2. installs Lean's version manager, elan, if `lake` is not found (into ~/.elan);
#   3. in the Lean project: downloads Lean and Mathlib's prebuilt files (`lake exe cache get`);
#   4. checks that the `claude` command is installed (it cannot log in for you);
#   5. a free test run: Lean Review without the AI (--no-ai) on one small file.
# The Lean project is ../lean-project unless LEAN_PROJECT is set (LEAN_PROJECT=/path/to/project ./setup.sh).
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
LEAN_PROJECT="${LEAN_PROJECT:-$HERE/../lean-project}"
TEST_FILE="${TEST_FILE:-MyProject/Basic.lean}"  # step 5
export PATH="$HOME/.elan/bin:$PATH"

say()  { printf '\n== %s\n' "$*"; }
fail() { printf '\nSETUP STOPPED: %s\n' "$*" >&2; exit 1; }

say "1. tools"
for t in git python3 curl; do
  command -v "$t" >/dev/null || fail "'$t' is not installed; install it and run ./setup.sh again"
done
python3 -c 'import sys; sys.exit(sys.version_info < (3, 9))' \
  || fail "python3 is older than 3.9 ($(python3 --version))"
echo "git, python3 ($(python3 --version 2>&1)), curl: ok"

say "2. Lean (elan)"
if command -v lake >/dev/null; then
  echo "lake found: $(command -v lake)"
else
  echo "installing elan into ~/.elan (Lean's version manager)…"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
  command -v lake >/dev/null || fail "elan installed but 'lake' still not found"
fi

say "3. Lean project and Mathlib"
[ -f "$LEAN_PROJECT/lakefile.lean" ] || fail "no Lean project at $LEAN_PROJECT (set LEAN_PROJECT=/path/to/project)"
LEAN_PROJECT="$(cd "$LEAN_PROJECT" && pwd)"
echo "Lean project: $LEAN_PROJECT (Lean $(cat "$LEAN_PROJECT/lean-toolchain"))"
(cd "$LEAN_PROJECT" && lake exe cache get) || fail "'lake exe cache get' failed in $LEAN_PROJECT"

say "4. claude command"
if command -v claude >/dev/null; then
  echo "claude found: $(claude --version 2>/dev/null || echo '?')"
  echo "If you have never used it on this machine, run 'claude' once and log in."
else
  echo "NOT FOUND. Install Claude Code (https://docs.claude.com/en/docs/claude-code), run 'claude'"
  echo "once and log in, then run ./setup.sh again. (Steps 1-3 are done and will be skipped.)"
  exit 1
fi

say "5. free test run (no AI) on $TEST_FILE"
[ -f "$LEAN_PROJECT/$TEST_FILE" ] || fail "no file $LEAN_PROJECT/$TEST_FILE (set TEST_FILE=...)"
LOG="$(mktemp)"
if python3 "$HERE/review_file.py" "$LEAN_PROJECT" "$TEST_FILE" --no-ai >"$LOG" 2>&1; then
  out="$(sed -n 's/^programs only (--no-ai); outputs kept in: //p' "$LOG")"
  [ -s "$out/program_checks.json" ] || { cat "$LOG"; fail "the test run wrote no program results"; }
  echo "program results written: ok"
  # --no-ai keeps its throwaway workspace (the parent of out/); delete it
  [ -n "$out" ] && rm -rf "$(dirname "$out")"
  rm -f "$LOG"
  say "SETUP DONE. Start the run with ./run_all.sh (see its first lines)."
else
  cat "$LOG"; fail "the test run failed (output above)"
fi
