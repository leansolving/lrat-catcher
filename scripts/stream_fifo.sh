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
# The checker is bounded by CHECK_TIMEOUT seconds (default 300; needs
# `timeout`), so a solver that never opens the FIFO cannot hang the script.
#
# Usage: scripts/stream_fifo.sh [runs]        (from anywhere; cds to repo root)
set -u
cd "$(dirname "$0")/.."
RUNS="${1:-5}"
CHECK_TIMEOUT="${CHECK_TIMEOUT:-300}"
FIFO=.lake/stream-test/cert.fifo
SOLVER=""

cleanup () {
  if [ -n "$SOLVER" ]; then kill "$SOLVER" 2>/dev/null; wait "$SOLVER" 2>/dev/null; fi
  rm -f "$FIFO"
}
trap cleanup EXIT
trap 'exit 1' INT TERM HUP

command -v timeout > /dev/null || { echo "stream_fifo.sh: timeout not found" 1>&2; exit 1; }
command -v cadical > /dev/null || { echo "stream_fifo.sh: cadical not found in PATH" 1>&2; exit 1; }
VER=$(timeout 30 cadical --version 2>&1) || { echo "stream_fifo.sh: cadical --version failed: $VER" 1>&2; exit 1; }
echo "stream_fifo.sh: cadical $VER"

mkdir -p .lake/stream-test
rm -f "$FIFO"
mkfifo "$FIFO" || exit 1

# build the test module's imports once
timeout 900 lake build LRATCatcher.StreamImport || exit 1

for i in $(seq 1 "$RUNS"); do
  cadical --lrat --no-binary --no-factor examples/php43/base.cnf "$FIFO" > /dev/null &
  SOLVER=$!
  timeout "$CHECK_TIMEOUT" lake lean LRATCatcher/Tests/StreamFifoTest.lean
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
