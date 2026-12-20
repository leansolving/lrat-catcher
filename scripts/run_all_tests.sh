#!/bin/bash
# Runs the whole test set, one process at a time, and prints one line per
# step:
#
#   1. lake build                      (the library)
#   1b. lake build LRATCatcher.Tests.<Name> ... (all test modules of the README
#      list in one call, bounded by 1800 s: every module must build with
#      `lake build`, C output included; cases that cannot be compiled to C on
#      this Lean version are in scripts/soundness_tests.sh)
#   2. every test module of the README list, with `lake lean FILE`: the module
#      is elaborated afresh on every run (a `lake build` of an unchanged
#      module replays its cached result, and certificate files are not Lake
#      dependencies, so a changed certificate would not be re-checked);
#      `lake lean` also loads the precompiled library, as `lake build` does
#      (LRATCatcher/Tests/TestSupport.lean and InitSupport.lean are support
#      modules without tests of their own: StatementFidelityTest imports both,
#      CommandValidateTest imports TestSupport; StreamFifoTest is run by
#      step 6)
#   3. StreamCnfTest.lean              (root-level test file, same way)
#   4. scripts/soundness_tests.sh      (REQUIRED: failed checks that must end
#                                       the Lean process; see the README)
#   5. scripts/soundness_tests.sh --selftest
#   6. scripts/stream_fifo.sh 1        (StreamFifoTest through a FIFO)
#   7. scripts/worker_exitcodes_test.sh
#   8. scripts/downstream_test.sh      (a temporary project that depends on
#                                       this checkout)
#
# Ends with "ALL OK", or lists the failed steps and exits 1; the logs of all
# steps are kept in a directory whose path is printed (removed when all
# steps pass). Each step is bounded by `timeout` (if installed): STEP_TIMEOUT
# seconds (default 900), step 1b, soundness_tests.sh and downstream_test.sh
# 1800.
#
# Usage: scripts/run_all_tests.sh [--quick]   (from anywhere; cds to repo root)
#   --quick  skips LeafBench (solves PHP(10,9) at elaboration time, the
#            longest test module; about 10 s on a recent machine, more on a
#            slow one) in steps 1b and 2. No other step is skipped.
# The solver-based modules (DecideTest, LeafBench, StreamCmdTest) and
# stream_fifo.sh need a SAT solver (see the README); stream_fifo.sh needs
# `cadical` on PATH. Works with bash 3.2 (macOS) and later.
set -u
cd "$(dirname "$0")/.."
QUICK=no
case "${1:-}" in
  --quick) QUICK=yes ;;
  "") ;;
  *) echo "usage: scripts/run_all_tests.sh [--quick]" 1>&2; exit 1 ;;
esac

MODULES="ReflectTest CoverTest KernelTest DecideTest LeafBench SchurTest RamseyTest
  ValidateTest StreamTest StreamCmdTest TwoStreamTest PresolveTest
  StreamChainPadTest RatTest SnapshotEdgeTest FactorTest StreamAcceptsTest
  StreamAuditTest NumeralInstanceTest StatementFidelityTest CommandValidateTest RupTest
  EscapeTest StreamCheckCmdTest"

LOGD=$(mktemp -d "${TMPDIR:-/tmp}/run_all_tests.XXXXXX") || exit 1
HAVE_TIMEOUT=no
command -v timeout > /dev/null && HAVE_TIMEOUT=yes
FAILED=""
NSTEP=0
T0=$SECONDS

# step NAME LIMIT CMD...: run CMD with its output in $LOGD/NAME.log
step () {
  local name=$1 limit=$2 rc t=$SECONDS to=()
  shift 2
  [ "$HAVE_TIMEOUT" = yes ] && to=(timeout "$limit")
  NSTEP=$((NSTEP + 1))
  local log="$LOGD/$(printf '%s' "$name" | tr ' /' '__').log"
  ${to[@]+"${to[@]}"} "$@" > "$log" 2>&1; rc=$?
  if [ "$rc" -eq 0 ]; then
    printf 'ok    %-40s %4ss\n' "$name" $((SECONDS - t))
  else
    printf 'FAIL  %-40s %4ss  exit %s, log %s\n' "$name" $((SECONDS - t)) "$rc" "$log"
    FAILED="$FAILED  $name
"
  fi
}

ST=${STEP_TIMEOUT:-900}
step "lake build" "$ST" lake build
# all listed test modules in one `lake build` call (with C output, which
# `lake lean` does not produce): a module that cannot be built fails here
TARGETS=""
for t in $MODULES; do
  [ "$QUICK" = yes ] && [ "$t" = LeafBench ] && continue
  TARGETS="$TARGETS LRATCatcher.Tests.$t"
done
# shellcheck disable=SC2086
step "lake build (test modules)" 1800 lake build $TARGETS
for t in $MODULES; do
  if [ "$QUICK" = yes ] && [ "$t" = LeafBench ]; then
    echo "skip  $t (--quick)"
    continue
  fi
  step "$t" "$ST" lake lean "LRATCatcher/Tests/$t.lean"
done
step "StreamCnfTest.lean" "$ST" lake lean StreamCnfTest.lean
step "soundness_tests.sh" 1800 scripts/soundness_tests.sh
step "soundness_tests.sh --selftest" "$ST" scripts/soundness_tests.sh --selftest
step "stream_fifo.sh 1" "$ST" scripts/stream_fifo.sh 1
step "worker_exitcodes_test.sh" "$ST" scripts/worker_exitcodes_test.sh
step "downstream_test.sh" 1800 scripts/downstream_test.sh

echo "$NSTEP steps, $((SECONDS - T0))s"
if [ -n "$FAILED" ]; then
  echo "FAILED steps (logs in $LOGD):" 1>&2
  printf '%s' "$FAILED" 1>&2
  exit 1
fi
rm -rf "${LOGD:?}"
echo "ALL OK"
