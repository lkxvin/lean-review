#!/usr/bin/env bash
# Lean Review: review one Lean file, or every .lean file in a folder.
#
#   ./review.sh "PASTE PATHNAME HERE"
#
# The path can be a file or a folder anywhere on this computer, inside a Lean project that uses
# Mathlib. The project is found by going up from the path to the first folder that has a
# lakefile.lean or lakefile.toml. The first run also installs Lean (into ~/.elan) and downloads
# Mathlib's prebuilt files for that project; later runs skip this.
#
# Options, after the path:
#   --free         one file, programs only: no AI, no cost (a test; the outputs stay in a
#                  temporary folder whose path is printed, no report)
#   --model NAME   the Claude model for the AI step (default: review_file.py's default)
# A folder is reviewed one file at a time by run_all.sh, which can be stopped (Ctrl-C) and started
# again with the same command; finished files are skipped.
set -uo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"

fail() { printf '\nLEAN REVIEW STOPPED: %s\n' "$*" >&2; exit 1; }
[ $# -ge 1 ] || { sed -n '2,16p' "$0"; exit 2; }

TARGET="$1"; shift
FREE=""; MODEL=""
while [ $# -gt 0 ]; do
  case "$1" in
    --free) FREE=1 ;;
    --model) [ $# -ge 2 ] || fail "--model needs a name"; MODEL="$2"; shift ;;
    *) fail "unknown option: $1 (options: --free, --model NAME)" ;;
  esac
  shift
done

# 1. the path, and the Lean project it is in
[ -e "$TARGET" ] || fail "no such file or folder: $TARGET"
if [ -d "$TARGET" ]; then
  TARGET="$(cd "$TARGET" && pwd)"; START="$TARGET"
else
  case "$TARGET" in *.lean) ;; *) fail "not a .lean file: $TARGET" ;; esac
  START="$(cd "$(dirname "$TARGET")" && pwd)"; TARGET="$START/$(basename "$TARGET")"
fi
ROOT="$START"
while [ ! -f "$ROOT/lakefile.lean" ] && [ ! -f "$ROOT/lakefile.toml" ]; do
  [ "$ROOT" = "/" ] && fail "not inside a Lean project (no lakefile.lean or lakefile.toml in any folder above $TARGET)"
  ROOT="$(dirname "$ROOT")"
done
REL="${TARGET#"$ROOT"}"; REL="${REL#/}"
[ -n "$REL" ] || REL="."
echo "Lean project: $ROOT"
echo "to review:    $REL"

# 2. tools (first run only does any work)
command -v python3 >/dev/null || fail "python3 is not installed; install Python 3 and run this again"
python3 -c 'import sys; sys.exit(sys.version_info < (3, 9))' \
  || fail "python3 is older than 3.9 ($(python3 --version 2>&1))"
if ! command -v lake >/dev/null; then
  command -v curl >/dev/null || fail "curl is not installed (needed once, to install Lean)"
  echo "installing Lean's installer, elan, into ~/.elan (first run only)…"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none || fail "installing elan failed"
  command -v lake >/dev/null || fail "elan installed but 'lake' still not found"
fi
if [ -z "$FREE" ] && ! command -v claude >/dev/null; then
  fail "the 'claude' command is not installed. Install Claude Code, run 'claude' once and log in, then run this again (or add --free for a run without the AI)"
fi

# 3. Mathlib's prebuilt files for this project: downloaded once, again only if the project's
#    lake-manifest.json (which pins Mathlib's version) changes
mkdir -p "$HERE/runs"
STAMP="$HERE/runs/mathlib_ready.txt"
KEY="$ROOT $(cat "$ROOT/lake-manifest.json" "$ROOT/lean-toolchain" 2>/dev/null | python3 -c 'import hashlib,sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())')"
if ! grep -qxF "$KEY" "$STAMP" 2>/dev/null; then
  echo "downloading Lean and Mathlib's prebuilt files for this project (first run only; can take a few minutes)…"
  if (cd "$ROOT" && lake exe cache get); then
    echo "$KEY" >>"$STAMP"
  else
    echo "note: 'lake exe cache get' failed; going on (the build step will say if Mathlib is missing)" >&2
  fi
fi

# 4. the review
if [ -f "$TARGET" ]; then
  LOG="$(mktemp)"
  python3 "$HERE/review_file.py" "$ROOT" "$REL" ${FREE:+--no-ai} ${MODEL:+--model "$MODEL"} 2>&1 \
    | tee "$LOG"
  rc=${PIPESTATUS[0]}
  report="$(sed -n 's/^report: //p' "$LOG" | tail -1)"
  rm -f "$LOG"
  [ "$rc" -eq 3 ] && fail "this file does not compile, so it was not reviewed (Lean's errors are above)"
  [ "$rc" -eq 0 ] || fail "the review stopped with an error (exit code $rc; see above)"
  if [ -z "$FREE" ]; then
    printf '\nDone. Your report:\n%s\n' "$report/conventions.md"
  fi
else
  [ -z "$FREE" ] || fail "--free works on one file, not a folder"
  LEAN_PROJECT="$ROOT" MODEL="$MODEL" "$HERE/run_all.sh" "$REL"
fi
