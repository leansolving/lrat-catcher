#!/bin/bash
# Zero-storage streaming import test: PHP(4,3) streamed live from cadical
# through a FIFO into the Lean checker (Tests/StreamFifoTest.lean), run
# N times consecutively (default 5).
#
# The FIFO is the fixed path .lake/stream-test/cert.fifo (relative to the
# package root), which the test module names; this script creates it and
# removes it at exit, and on every exit path stops a solver it started
# (except after a SIGKILL of this script, which no trap can catch).
#
# Each run compiles the test module afresh with `lake lean` (which also
# loads the precompiled library; `lake env lean` would interpret it): Lake's
# rebuild check is content-hash based, so `touch` + `lake build` would NOT
# re-run an unchanged check (a run whose solver then blocks on the FIFO
# forever). Certificates are never Lake dependencies.
#
# The checker is bounded by CHECK_TIMEOUT seconds (default 300), so a solver
# that never opens the FIFO cannot hang the script; the solver version check
# and the build of the imports are bounded too (30 s, 900 s). The bound uses
# `timeout` if it is installed. Otherwise the command runs in the background
# and a watchdog sends SIGTERM to it and to its descendants (found with
# `pgrep -P`) when the time is up; the exit code is then 124, as with
# `timeout`.
#
# Usage: scripts/stream_fifo.sh [runs]        (from anywhere; cds to repo root)
set -u
cd "$(dirname "$0")/.."
RUNS="${1:-5}"
CHECK_TIMEOUT="${CHECK_TIMEOUT:-300}"
FIFO=.lake/stream-test/cert.fifo
TOMARK=.lake/stream-test/timed-out
SOLVER=""
BPID=""
WDPID=""
HAVE_TIMEOUT=no
command -v timeout > /dev/null && HAVE_TIMEOUT=yes

# killtree PID: SIGTERM to PID and then to its descendants (listed before
# PID is signalled; the watchdog subshell must end before its `sleep`, or it
# would go on to mark a timeout)
killtree () {
  local c kids
  kids=$(pgrep -P "$1" 2>/dev/null)
  kill -TERM "$1" 2>/dev/null
  for c in $kids; do killtree "$c"; done
}

# bounded SECS CMD...: run CMD and end it after SECS seconds (exit code 124)
bounded () {
  local secs=$1 rc
  shift
  if [ "$HAVE_TIMEOUT" = yes ]; then timeout "$secs" "$@"; return; fi
  rm -f "$TOMARK"
  "$@" &
  BPID=$!
  ( sleep "$secs"; : > "$TOMARK"; killtree "$BPID" ) &
  WDPID=$!
  wait "$BPID"; rc=$?
  BPID=""
  killtree "$WDPID"; wait "$WDPID" 2>/dev/null; WDPID=""
  if [ -e "$TOMARK" ]; then rc=124; rm -f "$TOMARK"; fi
  return $rc
}

cleanup () {
  if [ -n "$SOLVER" ]; then kill "$SOLVER" 2>/dev/null; wait "$SOLVER" 2>/dev/null; fi
  [ -z "$WDPID" ] || killtree "$WDPID"
  [ -z "$BPID" ] || killtree "$BPID"
  rm -f "$FIFO" "$TOMARK"
}
trap cleanup EXIT
trap 'exit 1' INT TERM HUP

mkdir -p .lake/stream-test
command -v cadical > /dev/null || { echo "stream_fifo.sh: cadical not found in PATH" 1>&2; exit 1; }
VER=$(bounded 30 cadical --version 2>&1) || { echo "stream_fifo.sh: cadical --version failed: $VER" 1>&2; exit 1; }
echo "stream_fifo.sh: cadical $VER"
[ "$HAVE_TIMEOUT" = yes ] || echo "stream_fifo.sh: no timeout command; bounded by a watchdog"

rm -f "$FIFO"
mkfifo "$FIFO" || exit 1

# build the test module's imports once
bounded 900 lake build LRATCatcher.StreamImport || exit 1

for i in $(seq 1 "$RUNS"); do
  cadical --lrat --no-binary --no-factor examples/php43/base.cnf "$FIFO" > /dev/null &
  SOLVER=$!
  bounded "$CHECK_TIMEOUT" lake lean LRATCatcher/Tests/StreamFifoTest.lean
  CRC=$?
  if [ "$CRC" -ne 0 ]; then
    [ "$CRC" -eq 124 ] && echo "stream_fifo.sh: run $i: checker timed out after $CHECK_TIMEOUT s" 1>&2
    echo "stream_fifo.sh: run $i: check FAILED (exit $CRC)" 1>&2
    exit 1
  fi
  wait "$SOLVER"
  RC=$?
  SOLVER=""
  if [ "$RC" -ne 20 ]; then
    echo "stream_fifo.sh: run $i: solver exit $RC (expected 20)" 1>&2
    exit 1
  fi
  echo "stream_fifo.sh: run $i OK (zero certificate bytes on disk)"
done
echo "stream_fifo.sh: all $RUNS runs OK"
