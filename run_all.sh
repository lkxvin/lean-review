#!/usr/bin/env bash
# Run Lean Review (with the AI) on every .lean file in the given folders, one file at a time.
# Run ./setup.sh once first. Meant to be pasted into a tmux window and left running:
#
#   cd lean-review && ./run_all.sh MyProject
#
# Arguments: folders or .lean files, relative to the Lean project (e.g. MyProject, MyProject/Basics).
# The Lean project is ../lean-project unless LEAN_PROJECT is set. MODEL=... picks the Claude model
# (default: review_file.py's default).
#
# Safe to stop (Ctrl-C) and run again with the same command: a file is written to runs/done.tsv
# only when its review finished with exit code 0, and those files are skipped next time. A file
# that failed is tried again. Each review's report folder is reports/<folders>/<file>_<date>[_n]/ (the file's folders in the repo); done.tsv
# says which folder belongs to which file. Everything printed also goes to runs/run_all.log.
# Only files that compile enter Lean Review: review_file.py stops with exit code 3 on a file that
# does not compile (no copy, no AI call, no report). Such a file is listed in runs/not_compiled.tsv,
# is not counted as a failure, and is checked again on the next run (a build only, so cheap).
# The run stops by itself after 3 failed reviews in a row (e.g. claude not logged in, or out of
# usage), so it does not go through the whole list writing failed reports.
set -uo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
LEAN_PROJECT="${LEAN_PROJECT:-$HERE/../lean-project}"
MAX_FAILS_IN_A_ROW=3
export PATH="$HOME/.elan/bin:$PATH"

[ $# -gt 0 ] || { sed -n '2,8p' "$0"; exit 2; }
[ -f "$LEAN_PROJECT/lakefile.lean" ] || [ -f "$LEAN_PROJECT/lakefile.toml" ] \
  || { echo "no Lean repo (lakefile.lean or lakefile.toml) at $LEAN_PROJECT (set LEAN_PROJECT=...)"; exit 1; }
LEAN_PROJECT="$(cd "$LEAN_PROJECT" && pwd)"
RUNS="$HERE/runs"
mkdir -p "$RUNS"
DONE="$RUNS/done.tsv"
LOG="$RUNS/run_all.log"
[ -f "$DONE" ] || printf 'file\texit_code\tseconds\treport\n' >"$DONE"
NOT_COMPILED=3                      # review_file.py's exit code for a file that does not compile
NOCOMP="$RUNS/not_compiled.tsv"
[ -f "$NOCOMP" ] || printf 'file\tdate\treason\n' >"$NOCOMP"

# only one copy at a time (two would compete for memory and for the same done list)
LOCK="$RUNS/.lock"
mkdir "$LOCK" 2>/dev/null || { echo "already running (or a stale lock: remove $LOCK)"; exit 1; }
trap 'rmdir "$LOCK" 2>/dev/null' EXIT
trap 'echo; echo "stopped by Ctrl-C; run the same command again to continue"; exit 130' INT TERM

# the file list: every .lean file under the arguments, sorted, relative to the repo
LIST="$RUNS/.list"
: >"$LIST"
for a in "$@"; do
  [ -e "$LEAN_PROJECT/$a" ] || { echo "not in the repo $LEAN_PROJECT: $a"; exit 1; }
  # .lake holds the repo's dependencies (Mathlib's own files): never reviewed
  (cd "$LEAN_PROJECT" && find "$a" -name '*.lean' -type f -not -path '*/.lake/*') >>"$LIST"
done
sort -u -o "$LIST" "$LIST"
total=$(wc -l <"$LIST" | tr -d ' ')
# how many files of the list are in done.tsv with exit code 0
count_done() { cut -f1,2 "$DONE" | grep -c -F -x -f <(awk '{print $0 "\t0"}' "$LIST") || true; }
is_done() { cut -f1,2 "$DONE" | grep -q -F -x "$(printf '%s\t0' "$1")"; }
already=$(count_done)

log() { printf '%s %s\n' "$(date '+%Y-%m-%d %H:%M:%S')" "$*" | tee -a "$LOG"; }
log "start: $total files under: $*; $already already done; repo: $LEAN_PROJECT"

n=0; fails=0; nocomp=0
while IFS= read -r f; do
  n=$((n + 1))
  if is_done "$f"; then continue; fi
  log "[$n/$total] $f"
  t0=$(date +%s)
  python3 "$HERE/review_file.py" "$LEAN_PROJECT" "$f" ${MODEL:+--model "$MODEL"} </dev/null \
    2>&1 | tee -a "$LOG" | tee "$RUNS/.current"
  rc=${PIPESTATUS[0]}
  secs=$(( $(date +%s) - t0 ))
  report="$(sed -n 's/^report: //p' "$RUNS/.current" | tail -1)"
  if [ "$rc" -eq 0 ]; then
    printf '%s\t0\t%s\t%s\n' "$f" "$secs" "$report" >>"$DONE"
    fails=0
    log "[$n/$total] done in ${secs}s: ${report:-no report folder}"
  elif [ "$rc" -eq "$NOT_COMPILED" ]; then
    nocomp=$((nocomp + 1))
    reason="$(sed -n 's/^not reviewed: //p' "$RUNS/.current" | tail -1)"
    printf '%s\t%s\t%s\n' "$f" "$(date '+%Y-%m-%d %H:%M:%S')" "$reason" >>"$NOCOMP"
    log "[$n/$total] does not compile; not reviewed (listed in runs/not_compiled.tsv)"
  else
    fails=$((fails + 1))
    log "[$n/$total] FAILED (exit code $rc, ${secs}s); will be tried again next run"
    if [ "$fails" -ge "$MAX_FAILS_IN_A_ROW" ]; then
      log "stopping: $fails failures in a row. Check the output above (is claude logged in?)."
      exit 1
    fi
  fi
done <"$LIST"

left=$(( total - $(count_done) ))
log "finished: $((total - left)) of $total files done; $left not done, of which $nocomp do not compile (runs/not_compiled.tsv) and $((left - nocomp)) failed (run again to retry them)"
