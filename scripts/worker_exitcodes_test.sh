#!/bin/bash
# Test of the exit-code rule of the generated worker script `worker-live.sh`
# (template in CoverStream.lean). A job farm requeues a worker that exits 99
# and gives up on one that exits 2, so a rejected certificate classified as
# 99 would be requeued forever, and an outside signal classified as 2 would
# lose a chunk.
#
# The script builds `lratcatch-cover-stream`, generates the module set of the
# PHP(4,3) example (examples/php43/) into a directory it creates with
# `mktemp -d` (removed at exit), takes from the GENERATED worker-live.sh the
# function `checker_failed` and the verdict lines at its end (from
# '# every leaf was fed' to the end), and runs both on recorded checker
# outcomes (the files lean.rc and lean.out that the worker writes):
#
#   * status 0: the verdict lines exit 0 ("accepted");
#   * status 1 with the stream-check message (a rejected certificate), or
#     with an elaboration error: 2;
#   * status 128 + n, or status 1 with 'Lean exited with code 128 + n', for
#     the signals the worker header lists under 99 (HUP, INT, KILL, ALRM,
#     TERM, XCPU): 99;
#   * the same for crash signals (SEGV, ABRT, BUS, ILL, FPE): 2;
#   * no status file, or an empty one: 99.
#
# Signal numbers come from `kill -l`, so they are the platform's own.
# Prints "ALL OK" or the failed checks and exits 1. bash 3.2 (macOS) and later.
# Usage: scripts/worker_exitcodes_test.sh   (from anywhere; cds to repo root)
set -u
cd "$(dirname "$0")/.."
[ -f lakefile.toml ] || { echo "not at the package root" 1>&2; exit 1; }
TO=()
command -v timeout > /dev/null && TO=(timeout 600)

${TO[@]+"${TO[@]}"} lake build lratcatch-cover-stream > /dev/null 2>&1 \
  || { echo "lake build lratcatch-cover-stream failed" 1>&2; exit 1; }
GEN="$PWD/.lake/build/bin/lratcatch-cover-stream"
EX="$PWD/examples/php43"

TMPD=$(mktemp -d "${TMPDIR:-/tmp}/workerexit.XXXXXX") || exit 1
trap 'rm -rf "${TMPD:?}"' EXIT
mkdir "$TMPD/streams" "$TMPD/work" || exit 1

# the generator writes the module set relative to the current directory
( cd "$TMPD" && ${TO[@]+"${TO[@]}"} "$GEN" "$EX/base.cnf" "$EX/cubes.icnf" "$EX/cover.lrat" \
    /dev/null /dev/null /dev/null "$TMPD/streams" WExit --root WorkerExitProbe ) \
  > "$TMPD/gen.out" 2>&1 || { echo "generator failed:" 1>&2; cat "$TMPD/gen.out" 1>&2; exit 1; }
W="$TMPD/WorkerExitProbe/WExit/worker-live.sh"
[ -s "$W" ] || { echo "no worker-live.sh generated" 1>&2; cat "$TMPD/gen.out" 1>&2; exit 1; }

FN=$(grep '^checker_failed () ' "$W")
[ "$(printf '%s\n' "$FN" | grep -c .)" -eq 1 ] \
  || { echo "expected one definition of checker_failed in worker-live.sh" 1>&2; exit 1; }
TAIL=$(sed -n '/^# every leaf was fed/,$p' "$W")
case $TAIL in
  *'checker_failed; fail=$?'*'exit $fail'*) ;;
  *) echo "verdict lines of worker-live.sh not found" 1>&2; exit 1 ;;
esac
# the header documents the six signals of the 99 class
grep -q 'HUP, INT, KILL, ALRM, TERM or XCPU' "$W" \
  || { echo "worker-live.sh header no longer lists the 99 signals" 1>&2; exit 1; }

eval "$FN"
WORK="$TMPD/work"
FAILS=0
NCHECK=0

# set_outcome RC OUT: record a checker outcome (RC `none`: no status file,
# `empty`: an empty one, as left by a subshell ended before it wrote)
set_outcome () {
  rm -f "$WORK/lean.rc"
  case $1 in
    none) ;;
    empty) : > "$WORK/lean.rc" ;;
    *) printf '%s\n' "$1" > "$WORK/lean.rc" ;;
  esac
  printf '%s\n' "$2" > "$WORK/lean.out"
}

# expect RC OUT EXPECTED: checker_failed returns EXPECTED (for RC 0 it is
# not called) and the verdict lines exit with EXPECTED (0 for RC 0)
expect () {
  local got
  NCHECK=$((NCHECK + 1))
  set_outcome "$1" "$2"
  if [ "$1" != 0 ]; then
    checker_failed; got=$?
    if [ "$got" -ne "$3" ]; then
      echo "FAIL checker_failed: status '$1', output '$2': got $got, expected $3"
      FAILS=$((FAILS + 1))
    fi
  fi
  ( J=1; LEANPID=; eval "$TAIL" ) > /dev/null 2>&1; got=$?
  if [ "$got" -ne "$3" ]; then
    echo "FAIL verdict: status '$1', output '$2': worker exit $got, expected $3"
    FAILS=$((FAILS + 1))
  else
    echo "ok: status '$1', output '${2:0:60}' -> $got"
  fi
}

code () { echo $((128 + $(kill -l "$1"))); }

# accepted
expect 0 "Build completed successfully" 0
# a rejected certificate: the stream check message and Lean's exit 1
expect 1 "lrat-catcher: stream check failed (.lake/s/leaf1.fifo): block 0 rejected by the checker; terminating (run lrat_stream_check for details)
error: Lean exited with code 1" 2
# a module that did not elaborate
expect 1 "error: LRATCatcher/Generated/X/Chunk1.lean:3:0: unknown identifier
error: Lean exited with code 1" 2
# outside signals: 99, by the subshell status and by Lake's message
for s in HUP INT KILL ALRM TERM XCPU; do
  c=$(code $s)
  expect "$c" "" 99
  expect 1 "error: Lean exited with code $c" 99
done
# crash signals: 2
for s in SEGV ABRT BUS ILL FPE; do
  c=$(code $s)
  expect "$c" "" 2
  expect 1 "error: Lean exited with code $c" 2
done
# a longer number that starts with a 99 code is not that code
expect 1 "error: Lean exited with code $(code KILL)0" 2
# no recorded status
expect none "" 99
expect empty "" 99

if [ "$FAILS" -eq 0 ]; then
  echo "$NCHECK cases"
  echo "ALL OK"
else
  echo "$FAILS failed check(s) of $NCHECK cases" 1>&2
  exit 1
fi
