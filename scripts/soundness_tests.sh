#!/bin/bash
# Soundness regression tests for the stream commands, the statement check
# of the commands (N13), their axiom check (N14) and the `_unsafe_rec` cases
# that cannot be compiled to C on Lean v4.37.0 (N15, not buildable by
# `lake build`), and the negative controls of the RUP-only kernel checker
# `+rup` (N16) and the kernel-mode commands under `-Ddebug.skipKernelTC=true`
# (N17): each case is a Lean
# file under LRATCatcher/Tests/Negative/ (not part of the default build
# target), run by ONE lean process at a time. The G cases run the module
# generators on malformed DIMACS and iCNF input (validation before anything
# is written; the commands are tested in Tests/CommandValidateTest.lean). A case asserts the exit code,
# substrings that must occur (or must not occur) in its output (stdout and
# stderr are captured in separate files and both are searched), and whether
# the file's last line (`#eval IO.println "NEGTEST_MARKER_END"`) was reached.
# Process exits cannot be caught inside Lean (`#guard_msgs`), hence a script.
#
# Modes: `env` runs `lake env lean -o OLEAN FILE` (library interpreted),
# `lake` runs `lake lean FILE -- -o OLEAN` (precompiled library loaded). For
# the cases where a failed stream check terminates the process, the script
# also asserts that no .olean was written.
#
# A failed case is reported and the run goes on; at the end the script lists
# the failed cases and exits 1, or prints the number of cases and "ALL OK".
#
# Usage: scripts/soundness_tests.sh             (from anywhere; cds to repo root)
#        scripts/soundness_tests.sh --selftest  (runs cases with deliberately
#          wrong expectations through the same functions; they must be
#          reported as failures, and the summary must not print ALL OK)
# Works with bash 3.2 (macOS) and later.
set -u
cd "$(dirname "$0")/.."
NEG=LRATCatcher/Tests/Negative
MARKER=NEGTEST_MARKER_END
OUTD=$(mktemp -d "${TMPDIR:-/tmp}/negtest.XXXXXX") || exit 1
trap 'rm -rf "$OUTD"' EXIT
HAVE_TIMEOUT=no
command -v timeout > /dev/null && HAVE_TIMEOUT=yes

N=0            # cases finished
FAILED=""      # failed cases, one per line
CUR=""         # current case: "NAME (MODE)"
CUR_DIR=""     # its output directory
CUR_BAD=no     # did a check of the current case fail

# fail REASON: record a failed check of the current case
fail () {
  echo "FAIL $CUR: $1" 1>&2
  CUR_BAD=yes
}

# found S: does S occur in the stdout or stderr of the current case
found () { grep -q -F -- "$1" "$CUR_DIR/out" "$CUR_DIR/err"; }

# run_case_open NAME MODE EXPECTED_RC MARKER FILE SPEC...
# MARKER: `yes` (printed), `no` (absent) or `any`; `no` and `any` also
# assert that no .olean was written. EXPECTED_RC 0 also asserts that an .olean was written.
# SPEC: a substring that must occur, or `!SUBSTRING` that must not occur.
# The case gets its own directory; the lean process sees NEGTEST_TMP (that
# directory) and TMPDIR (a subdirectory `tmp`). CASE_TIMEOUT (seconds,
# default 600) bounds the process. The environment of the caller is passed
# on (set LRATCATCHER_STREAM_BLOCK in front of the call for a case that
# needs it). CASE_LEAN_ARGS (default empty, split at spaces) are extra
# arguments of the lean process, such as `-Dopt=value`. Further checks may
# follow; finish_case ends the case.
run_case_open () {
  local name=$1 mode=$2 rc_exp=$3 marker=$4 file=$5
  shift 5
  CUR="$name ($mode)"
  CUR_BAD=no
  CUR_DIR="$OUTD/$name.$mode"
  mkdir -p "$CUR_DIR/tmp"
  local olean="$CUR_DIR/olean" rc to=() la=()
  [ "$HAVE_TIMEOUT" = yes ] && to=(timeout "${CASE_TIMEOUT:-600}")
  [ -n "${CASE_LEAN_ARGS:-}" ] && read -r -a la <<< "$CASE_LEAN_ARGS"
  case $mode in
    env) NEGTEST_TMP="$CUR_DIR" TMPDIR="$CUR_DIR/tmp" ${to[@]+"${to[@]}"} \
           lake env lean ${la[@]+"${la[@]}"} -o "$olean" "$file" > "$CUR_DIR/out" 2> "$CUR_DIR/err"; rc=$? ;;
    lake) NEGTEST_TMP="$CUR_DIR" TMPDIR="$CUR_DIR/tmp" ${to[@]+"${to[@]}"} \
           lake lean "$file" -- ${la[@]+"${la[@]}"} -o "$olean" > "$CUR_DIR/out" 2> "$CUR_DIR/err"; rc=$? ;;
    *) fail "unknown mode $mode"; return ;;
  esac
  [ "$rc" -eq "$rc_exp" ] || fail "exit code $rc, expected $rc_exp"
  local s
  for s in "$@"; do
    case $s in
      !*) found "${s#!}" && fail "message present: ${s#!}" ;;
      *) found "$s" || fail "message not found: $s" ;;
    esac
  done
  case $marker in
    yes) grep -q -x -F "$MARKER" "$CUR_DIR/out" "$CUR_DIR/err" || fail "marker missing" ;;
    no) found "$MARKER" && fail "marker present"
        [ -e "$olean" ] && fail ".olean written" ;;
    any) [ -e "$olean" ] && fail ".olean written" ;;
    *) fail "unknown marker expectation $marker" ;;
  esac
  # positive control for the .olean check: a successful case writes one
  if [ "$rc_exp" -eq 0 ]; then
    [ -s "$olean" ] || fail "no .olean written"
  fi
}

# finish_case: count the current case, report it, keep its output on failure
finish_case () {
  N=$((N + 1))
  if [ "$CUR_BAD" = yes ]; then
    FAILED="$FAILED$CUR
"
    { echo "---- stdout of $CUR:"; cat "$CUR_DIR/out"
      echo "---- stderr of $CUR:"; cat "$CUR_DIR/err"; echo "----"; } 1>&2
  else
    echo "ok $CUR"
  fi
}

run_case () { run_case_open "$@"; finish_case; }

# run_gen_case NAME EXPECTED_RC SPEC EXE ARG...: run the generator EXE
# (.lake/build/bin) with ARG... in an empty directory (the generators write
# relative to the current directory). SPEC: a substring that must occur in
# its output. EXPECTED_RC 0: files must be written; otherwise none.
run_gen_case () {
  local name=$1 rc_exp=$2 spec=$3 exe=$4 rc to=()
  shift 4
  CUR="$name (gen)"
  CUR_BAD=no
  CUR_DIR="$OUTD/$name.gen"
  mkdir -p "$CUR_DIR/cwd"
  [ "$HAVE_TIMEOUT" = yes ] && to=(timeout 120)
  ( cd "$CUR_DIR/cwd" && ${to[@]+"${to[@]}"} "$ROOT/.lake/build/bin/$exe" "$@" ) \
    > "$CUR_DIR/out" 2> "$CUR_DIR/err"; rc=$?
  [ "$rc" -eq "$rc_exp" ] || fail "exit code $rc, expected $rc_exp"
  found "$spec" || fail "message not found: $spec"
  if [ "$rc_exp" -eq 0 ]; then
    [ -n "$(ls -A "$CUR_DIR/cwd")" ] || fail "no files written"
  else
    [ -z "$(ls -A "$CUR_DIR/cwd")" ] || fail "files written: $(ls -A "$CUR_DIR/cwd")"
  fi
  finish_case
}

# no_process PATTERN: no process whose command line contains PATTERN, after
# up to 10 seconds (on macOS a solver may take a moment to end)
no_process () {
  local t=0
  while pgrep -f -- "$1" > /dev/null; do
    [ "$t" -ge 10 ] && { fail "process still running: $(pgrep -f -l -- "$1" | head -3)"; return; }
    sleep 1; t=$((t + 1))
  done
}

# summary: list failed cases and return 1, or print the count and ALL OK
summary () {
  if [ -n "$FAILED" ]; then
    echo "soundness_tests.sh: $N cases, FAILED:" 1>&2
    printf '%s' "$FAILED" | sed 's/^/  /' 1>&2
    return 1
  fi
  echo "soundness_tests.sh: $N cases"
  echo "ALL OK"
}

if ! lake build LRATCatcher.StreamImport LRATCatcher.RupCmd LRATCatcher.Tests.TestSupport > "$OUTD/build.out" 2>&1; then
  cat "$OUTD/build.out"; exit 1
fi

DIE="lrat-catcher: stream check failed"
NEGP=LRATCatcher/Tests/Negative

if [ "${1:-}" = "--selftest" ]; then
  # one correct expectation (must pass) and four wrong ones (must fail)
  run_case S0 lake 0 yes $NEG/N5.lean "ok1._native.native_decide.ax_1"
  run_case S1 lake 1 no $NEG/N5.lean "ok1._native.native_decide.ax_1"
  run_case S2 lake 0 yes $NEG/N5.lean "this text is not in the output"
  run_case S3 lake 0 yes $NEG/N5.lean "!ok1._native.native_decide.ax_1"
  run_case S4 lake 1 yes $NEG/N3c.lean "$DIE ($NEGP/cut.lrat)"
  expect="S1 (lake)
S2 (lake)
S3 (lake)
S4 (lake)
"
  if [ "$FAILED" != "$expect" ]; then
    echo "selftest FAILED: failed cases were:" 1>&2; printf '%s' "$FAILED" 1>&2; exit 1
  fi
  if (summary > "$OUTD/summary.out" 2>&1); then
    echo "selftest FAILED: summary exited 0" 1>&2; exit 1
  fi
  if grep -q "ALL OK" "$OUTD/summary.out"; then
    echo "selftest FAILED: summary printed ALL OK" 1>&2; exit 1
  fi
  echo "selftest OK: the correct case passed, the 4 wrong expectations were reported as failures, no ALL OK"
  exit 0
fi

# G: the module generators validate their DIMACS and iCNF input before
# they write anything (G0a, G0b: positive controls with well-formed input)
if lake build lratcatch-stream-gen lratcatch-cover-stream > "$OUTD/build_gen.out" 2>&1; then
  ROOT=$PWD
  MAL="$ROOT/LRATCatcher/Tests/malformed"
  PHP="$ROOT/examples/php43"
  run_gen_case G0a 0 "lratcatch-stream-gen" lratcatch-stream-gen \
    chunk "$PHP/leaf1.cnf" "$PHP/leaf1.lrat" GenOk 2
  run_gen_case G1 1 "malformed/midline.cnf:2: non-integer token 'c' in clause line" \
    lratcatch-stream-gen chunk "$MAL/midline.cnf" "$MAL/unsat2.lrat" GenBad 100
  run_gen_case G2 1 "malformed/percent.cnf:3: unrecognized line (not a comment, header, or clause): '%'" \
    lratcatch-stream-gen chunk "$MAL/percent.cnf" "$MAL/unsat2.lrat" GenBad 100
  run_gen_case G0b 0 "lratcatch-cover-stream" lratcatch-cover-stream \
    "$PHP/base.cnf" "$PHP/cubes.icnf" "$PHP/cover.lrat" /dev/null /dev/null /dev/null \
    streams GenOk --root GenProbe
  run_gen_case G3 1 "malformed/header.cnf:1: malformed header (expected 'p cnf <vars> <clauses>'): 'p cnf 1'" \
    lratcatch-cover-stream "$MAL/header.cnf" "$PHP/cubes.icnf" "$PHP/cover.lrat" \
    /dev/null /dev/null /dev/null streams GenBad --root GenProbe
  run_gen_case G4 1 "malformed/underscore.cnf:2: non-integer token '1_0' in clause line" \
    lratcatch-cover-stream "$MAL/underscore.cnf" "$PHP/cubes.icnf" "$PHP/cover.lrat" \
    /dev/null /dev/null /dev/null streams GenBad --root GenProbe
  run_gen_case G5 1 "malformed/token.icnf:1: non-integer token 'x' in cube line" \
    lratcatch-cover-stream "$PHP/base.cnf" "$MAL/token.icnf" "$PHP/cover.lrat" \
    /dev/null /dev/null /dev/null streams GenBad --root GenProbe
  run_gen_case G6 1 "malformed/header.icnf:1: malformed header (expected 'p inccnf'): 'p cnf 1 2'" \
    lratcatch-cover-stream "$PHP/base.cnf" "$MAL/header.icnf" "$PHP/cover.lrat" \
    /dev/null /dev/null /dev/null streams GenBad --root GenProbe
else
  CUR="G (build of the generators)"; CUR_BAD=yes; CUR_DIR="$OUTD"
  cp "$OUTD/build_gen.out" "$OUTD/out"; : > "$OUTD/err"
  finish_case
fi

for m in env lake; do
  # N1: regression tests: the derivations of `False` through the shared feed
  # constant of the earlier design no longer elaborate
  run_case N1a $m 1 yes $NEG/N1a.lean \
    "N1a.lean:15:14: error(lean.unknownIdentifier): Unknown identifier \`certFeed\`" \
    "N1a.lean:16:14: error(lean.unknownIdentifier): Unknown identifier \`certFeed\`"
  run_case N1b $m 1 yes $NEG/N1b.lean \
    "N1b.lean:15:13: error(lean.unknownIdentifier): Unknown identifier \`certFeed\`" \
    "N1b.lean:16:14: error(lean.unknownIdentifier): Unknown identifier \`LRATCatcher.certFeed\`" \
    "N1b.lean:17:7: error(lean.unknownIdentifier): Unknown identifier \`LRATCatcher.certFeedImpl\`"
  run_case N1d $m 1 yes $NEG/N1d.lean \
    "N1d.lean:14:14: error(lean.unknownIdentifier): Unknown identifier \`certFeed\`"
  # N2: a streamed import succeeds (exactly the standard axioms and its
  # native axiom, no sorryAx) and declares no feed constant
  run_case N2a $m 1 yes $NEG/N2a.lean \
    "'leaf1' depends on axioms: [propext, Classical.choice, Quot.sound, leaf1._native.native_decide.ax_1]" \
    "N2a.lean:22:22: error(lean.unknownIdentifier): Unknown identifier \`leaf1_feed\`"
  # N3: `= true` with a missing, empty, truncated (plain and compacting)
  # certificate, a certificate of another formula, the command on a
  # truncated one, a truncated one with Elab.async true, the compacting
  # command with a certificate renumbered for another k, and binary data
  # with garbage: the process terminates with the path and the reason
  run_case N3a $m 1 no $NEG/N3a.lean "$DIE ($NEGP/no-such-file.lrat): no such file or directory"
  run_case N3b $m 1 no $NEG/N3b.lean "$DIE ($NEGP/empty.lrat): stream ended or block 0 malformed"
  run_case N3c $m 1 no $NEG/N3c.lean "$DIE ($NEGP/cut.lrat): stream ended or block 1 malformed"
  run_case N3d $m 1 no $NEG/N3d.lean "$DIE ($NEGP/cut.lrat): stream ended or block 1 malformed"
  run_case N3e $m 1 no $NEG/N3e.lean "$DIE (examples/php43/leaf1.lrat): block 0 rejected by the checker"
  run_case N3f $m 1 no $NEG/N3f.lean "$DIE ($NEGP/cut.lrat): stream ended or block 1 malformed"
  run_case N3g $m 1 any $NEG/N3g.lean "$DIE ($NEGP/cut.lrat): stream ended or block 1 malformed"
  LRATCATCHER_STREAM_BLOCK=4 run_case N3h $m 1 no $NEG/N3h.lean \
    "$DIE (examples/php43/leaf1.k2b4.lrat): block 1 rejected by the checker"
  run_case N3i $m 1 no $NEG/N3i.lean "$DIE ($NEGP/bingarbage.lrat): stream ended or block 1 malformed"
  # N4: `= false`: with a valid certificate an ordinary tactic error and no
  # native axiom (the search ran and its control was found); with an
  # invalid one the process terminates
  run_case N4a $m 1 yes $NEG/N4a.lean \
    "N4a.lean:23:2: error: Tactic \`native_decide\` evaluated that the proposition" \
    "N4A_NO_NATIVE_AXIOM_CHECKED (control found [ctl._native.native_decide.ax_1"
  run_case N4b $m 1 no $NEG/N4b.lean "$DIE ($NEGP/cut.lrat): stream ended or block 1 malformed"
  # N5: the same proposition evaluated twice (unchanged regular file): both
  # succeed; N5b: a copy accepted once, then truncated: the second
  # evaluation reads it again and terminates the process
  run_case N5 $m 0 yes $NEG/N5.lean "ok1._native.native_decide.ax_1" "ok2._native.native_decide.ax_1"
  run_case N5b $m 1 no $NEG/N5b.lean \
    "'ok1' depends on axioms: [propext, Classical.choice, Quot.sound, ok1._native.native_decide.ax_1]" \
    "N5b: copy truncated" \
    "$DIE ($OUTD/N5b.$m/n5b-leaf1.lrat): stream ended or block 0 malformed" \
    "!ok2._native"
  # N6: writing checker state from outside (earlier design): no state-holding
  # constant exists
  run_case N6 $m 1 no $NEG/N6.lean \
    "N6.lean:24:2: error(lean.unknownIdentifier): Unknown constant \`_private.LRATCatcher.StreamImport.0.LRATCatcher.verifiedSlot\`" \
    "no opaque or IO.Ref constant among the" \
    "$DIE ($NEGP/empty.lrat): block counter exhausted"
  # N7: no kernel route to `= false`
  run_case N7 $m 1 yes $NEG/N7.lean \
    "N7.lean:17:29: error: Tactic \`decide\` failed to reduce" \
    "N7.lean:18:8: error: Not a definitional equality"
  # N9: block size 1 on the PHP(7,6) certificate with extension variables
  LRATCATCHER_STREAM_BLOCK=1 run_case N9 $m 0 yes $NEG/N9.lean \
    "php76_factor_b1._native.native_decide.ax_1" "N9 blocks: 976"
  # N10: compacting check with renumbered 4-line blocks (positive control)
  LRATCATCHER_STREAM_BLOCK=4 run_case N10 $m 0 yes $NEG/N10.lean \
    "leaf1_k1b4._native.native_decide.ax_1"
  # N11: lrat_stream on a satisfiable formula: the stream ends; no solver
  # process remains; the FIFO's temporary directory is left in place (as
  # the command's docstring states)
  run_case_open N11 $m 1 no $NEG/N11.lean "/negtest_sat_n11.fifo): stream ended or block 0 malformed"
  no_process negtest_sat_n11.fifo
  ls "$CUR_DIR"/tmp/*/negtest_sat_n11.fifo > /dev/null 2>&1 || fail "FIFO directory not found under TMPDIR"
  finish_case
  # N12: lrat_stream with a solver that never opens the FIFO: no hang
  LRATCATCHER_SOLVER=false CASE_TIMEOUT=120 run_case_open N12 $m 1 no $NEG/N12.lean \
    "/negtest_false_n12.fifo): stream ended or block 0 malformed"
  no_process negtest_false_n12.fifo
  finish_case
  # N13: a syntax handler in scope changes the statement of lrat_reflect
  # (native and kernel mode, Elab.async at its default): the command fails
  # with the statement error and no constant of the theorem remains
  run_case N13 $m 1 yes $NEG/N13.lean \
    "lrat_reflect: the elaborated statement of 'stringDrift' differs from the one the command intended" \
    "lrat_reflect: the elaborated statement of 'kernelDrift' differs from the one the command intended" \
    "N13_ABSENT_CHECKED"
  # N14: the axiom check of the commands (Elab.async at its default): a proof
  # replaced by sorry (option, tactic handler), a declared axiom, an axiom
  # named like the command's own native axiom but declared before, a native
  # axiom in kernel mode, an axiom of the user statement named like a global
  # native-evaluation axiom in kernel mode; each command fails and its
  # theorem is absent
  run_case N14 $m 1 yes $NEG/N14.lean \
    "lrat_reflect: the proof of 'p1' depends on the axiom(s) [sorryAx]" \
    "lrat_stream_cnf: the proof of 'p2' depends on the axiom(s) [sorryAx]" \
    "lrat_reflect_cnf: the proof of 'p3' depends on the axiom(s) [sorryAx]" \
    "lrat_reflect: the proof of 'p4' depends on the axiom(s) [userTrue]" \
    "lrat_reflect: the proof of 'fakeOwn' depends on the axiom(s) [fakeOwn._native.native_decide.ax_1_1]" \
    "lrat_reflect: the proof of 'p6' depends on the axiom(s) [p6._native.native_decide.ax_1_1], not allowed in kernel mode" \
    "lrat_reflect_cnf: the proof of 'p7' depends on the axiom(s) [Lean.trustCompiler], not allowed in kernel mode" \
    "N14_ABSENT_CHECKED"
  # N15: a constant `n._unsafe_rec` declared next to `n`: the positive control
  # evaluates to the replacement; lrat_assert_unsat rejects a base with one.
  # Not in a test module: C output (`lean -c`, run by `lake build`) of such a
  # module panics on Lean v4.37.0; neither mode here emits C
  run_case N15 $m 0 yes $NEG/N15.lean "N15_CHECKED"
  # N16: negative controls of the RUP-only kernel checker (`+rup`): a forged
  # certificate, a formula with a clause dropped (file and term mode; an
  # unknown hint in the renumbering), a clause altered (the emitter's RUP
  # check), a term that differs from the DIMACS file given with it (rejected
  # by the kernel in the input check `name.inp`: a constant and a list term,
  # a clause replaced and one dropped), a changed statement (file
  # mode; term mode: a section variable, a macro on the generated theorem),
  # RAT steps, chunk size 0, a private twin of an auxiliary name, the option
  # debug.skipKernelTC (+rup and +kernel); each command fails and its
  # constants are absent; no Lean PANIC
  SKIPMSG="the option \`debug.skipKernelTC\` is set: with it the kernel adds declarations without checking them, so kernel mode does not run"
  run_case N16 $m 1 yes $NEG/N16.lean \
    "N16.lean:47:0: error: lrat_reflect +rup: step 3 of the certificate is not a RUP step for this formula" \
    "N16.lean:50:0: error: lrat_reflect +rup: step 7 of the certificate uses the hint 4" \
    "N16.lean:53:0: error: lrat_reflect +rup: step 5 of the certificate is not a RUP step for this formula" \
    "N16.lean:60:0: error: lrat_reflect_cnf +rup: step 7 of the certificate uses the hint 4" \
    "N16.lean:73:0: error: lrat_reflect_cnf +rup: the clauses of the term, as sets of literals slot by slot, do not agree with the clauses of \"LRATCatcher/Tests/tiny.cnf\" (or their number differs): the kernel check of \`fakeTerm.inp\` failed" \
    "N16.lean:81:0: error: lrat_reflect_cnf +rup: the clauses of the term, as sets of literals slot by slot, do not agree with the clauses of \"LRATCatcher/Tests/tiny.cnf\" (or their number differs): the kernel check of \`fakeLen.inp\` failed" \
    "N16.lean:126:0: error: lrat_reflect_cnf +rup: the clauses of the term, as sets of literals slot by slot, do not agree with the clauses of \"LRATCatcher/Tests/tiny.cnf\" (or their number differs): the kernel check of \`fakeList.inp\` failed" \
    "!application type mismatch" \
    "lrat_reflect: the elaborated statement of 'driftFile' differs from the one the command intended" \
    "lrat_reflect +rup: the certificate has a RAT step (clause id 5); the +rup checker accepts RUP steps only. Use \`lrat_reflect +kernel\`" \
    "lrat_reflect_cnf +rup: the certificate has a RAT step (clause id 5); the +rup checker accepts RUP steps only. Use \`lrat_reflect_cnf +kernel\`" \
    "N16.lean:94:0: error: lrat_reflect +rup: the chunk size must be positive (got 0)" \
    "N16.lean:96:0: error: lrat_reflect_cnf +rup: the chunk size must be positive (got 0)" \
    "N16.lean:102:0: error: lrat_reflect_cnf: the elaborated statement of 'sectTerm' differs from the one the command intended" \
    "N16.lean:110:0: error: lrat_reflect_cnf: the elaborated statement of 'macroTerm' differs from the one the command intended" \
    "N16.lean:115:0: error: lrat_reflect +rup: the auxiliary constant \`q16.tree\` cannot be added: a private declaration \`q16.tree\` has already been declared" \
    "N16.lean:118:0: error: lrat_reflect_cnf +rup: $SKIPMSG" \
    "N16.lean:122:0: error: lrat_reflect_cnf: $SKIPMSG" \
    "!PANIC" \
    "N16_ABSENT_CHECKED"
  # N17: the kernel-mode commands (+rup, +kernel term and file mode) with
  # -Ddebug.skipKernelTC=true on the command line, on a satisfiable formula:
  # each command fails and its constants are absent
  CASE_LEAN_ARGS=-Ddebug.skipKernelTC=true run_case N17 $m 1 yes $NEG/N17.lean \
    "N17.lean:29:0: error: lrat_reflect_cnf +rup: $SKIPMSG" \
    "N17.lean:31:0: error: lrat_reflect_cnf: $SKIPMSG" \
    "N17.lean:33:0: error: lrat_reflect: $SKIPMSG" \
    "N17_ABSENT_CHECKED"
done

summary
