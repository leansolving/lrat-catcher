#!/bin/bash
# Downstream regression test: uses lrat-catcher the way a project that
# depends on it does. It creates a temporary Lake project `Downstream` that
# requires a snapshot of this checkout (working tree, without .lake and .git)
# as a git dependency, so Lake clones it into .lake/packages/LRATCatcher/ and
# builds it there, as for the dependency snippet in the README. In that
# project it
#
#   a. builds a module with `lrat_reflect` and the README's `lrat_reflect_cnf`
#      example (the first lean block of the README that uses
#      `lrat_reflect_cnf`, with its paths pointed into
#      .lake/packages/LRATCatcher/, plus its `example` line);
#   b. generates with `lake exe` and builds, with --root Downstream.Generated,
#      a lratcatch-cover-parallel set for examples/php43 and a
#      lratcatch-stream-gen chunk set for examples/php43/leaf1;
#   c. generates a lratcatch-cover-stream --compact 1 set with --root
#      Downstream.Generated for examples/php43 (K = 1, two chunk modules),
#      checks that its worker-live.sh finds lratcatch-compact-renumber, and
#      runs worker-live.sh for both chunks (solver: `cadical` on PATH, else
#      the CaDiCaL of the Lean toolchain; the free-space threshold
#      MIN_FREE_G of the generated script set to 0) and then its build.sh;
#   d. runs each of the three generators with the default root (refused in
#      a project that depends on lrat-catcher) and with the invalid roots
#      .A, A..B, A. and 1A.B: each run must exit 1 with its message and write
#      or delete no file;
#   e. creates a second project that requires the built dependency of the
#      first one with `path =` (no second build of the library), generates a
#      lratcatch-cover-stream --compact 1 set there and checks that its
#      worker-live.sh finds lratcatch-compact-renumber in the directory of
#      the generator.
#
# Prints one line per step and ends with "ALL OK" (exit 0), or lists the
# failed steps and exits 1; the temporary directory (under ${TMPDIR:-/tmp})
# is removed when all steps pass and kept, with the logs, otherwise. Each step
# is bounded by `timeout` (if installed): STEP_TIMEOUT seconds (default 1800).
# The generated worker-live.sh calls `timeout`: without that command the
# worker runs and the build.sh after them are skipped with a "skip" line,
# which is not a failure. The first build compiles the library in the
# dependency (a few minutes).
#
# Usage: scripts/downstream_test.sh   (from anywhere)
#   LRATCATCHER_DIR=PATH  test that checkout instead of this one
# Needs git, tar, and bash 3.2 or later; `timeout` for the worker runs.
set -u
# git variables of a calling repository (GIT_DIR, GIT_WORK_TREE,
# GIT_INDEX_FILE, ..., set for example in a git hook) would make the git
# commands below, also those of lake, act on that repository despite -C:
# unset them here, for this script and its children
GITVARS=$(git rev-parse --local-env-vars 2>/dev/null) || GITVARS=""
[ -n "$GITVARS" ] || GITVARS="GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_CONFIG
  GIT_CONFIG_PARAMETERS GIT_CONFIG_COUNT GIT_OBJECT_DIRECTORY GIT_DIR GIT_WORK_TREE
  GIT_IMPLICIT_WORK_TREE GIT_GRAFT_FILE GIT_INDEX_FILE GIT_NO_REPLACE_OBJECTS
  GIT_REPLACE_REF_BASE GIT_PREFIX GIT_SHALLOW_FILE GIT_COMMON_DIR"
for v in $GITVARS; do unset "$v"; done
cd "$(dirname "$0")/.."
DEP=$(cd "${LRATCATCHER_DIR:-.}" && pwd) || exit 1
[ -f "$DEP/lakefile.toml" ] && [ -f "$DEP/lean-toolchain" ] \
  || { echo "downstream_test.sh: no lrat-catcher checkout at $DEP" 1>&2; exit 1; }

WORK=$(mktemp -d "${TMPDIR:-/tmp}/lratcatch-downstream.XXXXXX") || exit 1
LOGD=$WORK/logs
mkdir -p "$LOGD"
HAVE_TIMEOUT=no
command -v timeout > /dev/null && HAVE_TIMEOUT=yes
ST=${STEP_TIMEOUT:-1800}
FAILED=""
NSTEP=0
T0=$SECONDS

# logof NAME: the log file of a step
logof () { printf '%s/%s.log' "$LOGD" "$(printf '%s' "$1" | tr ' /' '__')"; }

# step NAME CMD...: run CMD with its output in its log file; a shell
# function (exported with its variables) runs in `bash -c`, under the same
# time bound
step () {
  local name=$1 rc t=$SECONDS to=()
  shift
  [ "$HAVE_TIMEOUT" = yes ] && to=(timeout "$ST")
  [ "$(type -t "$1")" = function ] && set -- bash -c "$1"
  NSTEP=$((NSTEP + 1))
  local log; log=$(logof "$name")
  ${to[@]+"${to[@]}"} "$@" > "$log" 2>&1; rc=$?
  if [ "$rc" -eq 0 ]; then
    printf 'ok    %-40s %4ss\n' "$name" $((SECONDS - t))
  else
    printf 'FAIL  %-40s %4ss  exit %s, log %s\n' "$name" $((SECONDS - t)) "$rc" "$log"
    FAILED="$FAILED  $name
"
  fi
}

# expect_in LOG TEXT: the log of a step contains TEXT
expect_in () {
  grep -q -F -- "$2" "$(logof "$1")" && return 0
  echo "FAIL  $1: '$2' not in $(logof "$1")"
  FAILED="$FAILED  $1 (output)
"
}

# ---- the dependency: a git snapshot of the checkout ----
SRC=$WORK/src
P=$WORK/Downstream
snapshot () {
  mkdir -p "$SRC" || return 1
  # a git checkout (also a linked worktree, where .git is a file): its
  # tracked and untracked files, without the ignored ones and without .git
  if [ "$(git -C "$DEP" rev-parse --is-inside-work-tree 2>/dev/null)" = true ] &&
     [ "$(git -C "$DEP" rev-parse --show-toplevel 2>/dev/null)" = "$(cd "$DEP" && pwd -P)" ]; then
    ( cd "$DEP" && git ls-files -z -c -o --exclude-standard | tar cf - --null -T - )
  else
    ( cd "$DEP" && tar cf - --exclude=./.lake --exclude=./.git . )
  fi | ( cd "$SRC" && tar xf - ) || return 1
  # a .git entry here would let the git commands below act on another
  # repository
  if [ -e "$SRC/.git" ] || [ -L "$SRC/.git" ]; then
    echo "snapshot: $SRC/.git exists"; return 1
  fi
  git -C "$SRC" init -q &&
  git -C "$SRC" add -A &&
  git -C "$SRC" -c user.name=test -c user.email=test@localhost commit -q -m snapshot
}
export -f snapshot
export DEP SRC
step "snapshot of the checkout" snapshot
REV=$(git -C "$SRC" rev-parse HEAD 2>/dev/null || echo none)

mkdir -p "$P/Downstream"
cp "$DEP/lean-toolchain" "$P/"
cat > "$P/lakefile.toml" <<EOF
name = "Downstream"
defaultTargets = ["Downstream"]

[[require]]
name = "LRATCatcher"
git = "file://$SRC"
rev = "$REV"

[[lean_lib]]
name = "Downstream"
EOF
printf 'import LRATCatcher\n' > "$P/Downstream.lean"
cd "$P" || exit 1
PKG=.lake/packages/LRATCatcher
EX=$PKG/examples/php43

step "lake build (dependency)" lake build
if [ -n "$FAILED" ]; then
  echo "setup failed (logs in $LOGD), no further steps" 1>&2; exit 1
fi

# ---- a. lrat_reflect and the README example ----
readme_module () {
  {
    awk '/^```lean$/ { inb = 1; buf = ""; next }
         /^```$/ { if (inb && buf ~ /lrat_reflect_cnf/) { printf "%s", buf; exit } inb = 0; next }
         inb { buf = buf $0 "\n" }' "$PKG/README.md"
    grep -m 1 '^example : myCnf.Unsat := tiny_def_cmd$' "$PKG/README.md"
    printf '#print axioms tiny_cmd\n#print axioms tiny_def_cmd\n'
  } | sed "s|\"LRATCatcher/Tests/|\"$PKG/LRATCatcher/Tests/|g" > Downstream/Readme.lean
  grep -q '^lrat_reflect tiny_cmd ' Downstream/Readme.lean &&
  grep -q '^lrat_reflect_cnf tiny_def_cmd ' Downstream/Readme.lean &&
  grep -q '^example : myCnf.Unsat' Downstream/Readme.lean &&
  lake build Downstream.Readme
}
export -f readme_module
export PKG
step "a. README example" readme_module
expect_in "a. README example" "tiny_def_cmd._native.native_decide"

# ---- b. module sets of lratcatch-cover-parallel and lratcatch-stream-gen ----
step "b. cover-parallel generate" lake exe lratcatch-cover-parallel \
  "$EX/base.cnf" "$EX/cubes.icnf" "$EX/leaf" "$EX/cover.lrat" Php43P --root Downstream.Generated
step "b. cover-parallel build.sh" bash Downstream/Generated/Php43P/build.sh 1
expect_in "b. cover-parallel build.sh" "Downstream.Generated.Php43P.Main OK"
step "b. stream-gen chunk generate" lake exe lratcatch-stream-gen chunk \
  "$EX/leaf1.cnf" "$EX/leaf1.lrat" Php43S 5 --root Downstream.Generated
step "b. stream-gen chunk build.sh" bash Downstream/Generated/Php43S/build.sh 1
expect_in "b. stream-gen chunk build.sh" "Downstream.Generated.Php43S.Main OK"

# ---- c. lratcatch-cover-stream --compact: worker-live.sh and build.sh ----
SOLVER=$(command -v cadical || true)
if [ -z "$SOLVER" ]; then
  SOLVER="$(lake env printenv LEAN_SYSROOT 2>/dev/null)/bin/cadical"
fi
step "c. cover-stream --compact generate" lake exe lratcatch-cover-stream \
  "$EX/base.cnf" "$EX/cubes.icnf" "$EX/cover.lrat" /dev/null /dev/null /dev/null \
  "$WORK/streams" Php43C 1 --compact 1 --root Downstream.Generated
W=Downstream/Generated/Php43C/worker-live.sh
configure_worker () {
  [ -x "$SOLVER" ] || { echo "no solver: $SOLVER"; return 1; }
  grep -q '^SOLVER="cadical"$' "$W" || { echo "no SOLVER line in $W"; return 1; }
  grep -q '^MIN_FREE_G=8 ' "$W" || { echo "no MIN_FREE_G line in $W"; return 1; }
  # the test's copy only: its solver, and no free-space threshold
  sed -e "s|^SOLVER=\"cadical\"\$|SOLVER=\"$SOLVER\"|" -e 's|^MIN_FREE_G=8 |MIN_FREE_G=0 |' \
    "$W" > "$W.new" && mv "$W.new" "$W" &&
  lake build lratcatch-compact-renumber Downstream.Generated.Php43C.Chunk1:deps
}
# the lines of worker-live.sh that choose the renumbering tool, run here
# (in the current directory, the package root of the worker)
renumber_found () {
  local lines
  lines=$(grep -E '^GENBIN=|RENUMBER="\$(TOOLROOT|GENBIN)/' "$W")
  printf '%s\n' "$lines"
  [ -n "$lines" ] || { echo "no RENUMBER lines in $W"; return 1; }
  ( TOOLROOT=$PWD; eval "$lines"; echo "RENUMBER=$RENUMBER"; [ -x "$RENUMBER" ] )
}
export -f configure_worker renumber_found
export W SOLVER
step "c. worker configure and deps" configure_worker
step "c. worker finds the renumbering tool" renumber_found
if [ "$HAVE_TIMEOUT" = yes ]; then
  mkdir -p "$WORK/tmp"
  step "c. worker-live.sh 1" env TMPDIR="$WORK/tmp" bash "$W" 1
  expect_in "c. worker-live.sh 1" "Chunk1: accepted"
  step "c. worker-live.sh 2" env TMPDIR="$WORK/tmp" bash "$W" 2
  expect_in "c. worker-live.sh 2" "Chunk2: accepted"
  step "c. cover-stream build.sh" bash Downstream/Generated/Php43C/build.sh 1
  expect_in "c. cover-stream build.sh" "Downstream.Generated.Php43C.Main OK"
else
  echo "skip  c. worker-live.sh 1 and 2, cover-stream build.sh (skipped: no timeout command)"
fi

# ---- d. roots the generators refuse ----
# refuse_roots: each generator with the default root (in this project, which
# depends on lrat-catcher), with invalid roots and with a repeated --root
# exits 1 with its message, and no file of the project outside .lake changes:
# names and contents (cksum) are compared, including the certificate given
# to lratcatch-stream-gen with --delete-cert (a copy in refuse/)
refuse_roots () {
  local before after exe r rc out msg bad=0
  mkdir -p refuse && cp "$EX/leaf1.lrat" refuse/leaf1.lrat || return 1
  before=$(find . -path ./.lake -prune -o -type f -exec cksum {} + | sort; find . -path ./.lake -prune -o -print | sort)
  for exe in lratcatch-cover-parallel lratcatch-stream-gen lratcatch-cover-stream; do
    for r in default .A A..B A. 1A.B twice; do
      set --
      case $exe in
        lratcatch-cover-parallel)
          set -- "$EX/base.cnf" "$EX/cubes.icnf" "$EX/leaf" "$EX/cover.lrat" Refused ;;
        lratcatch-stream-gen)
          set -- chunk "$EX/leaf1.cnf" refuse/leaf1.lrat Refused 5 --delete-cert ;;
        lratcatch-cover-stream)
          set -- "$EX/base.cnf" "$EX/cubes.icnf" "$EX/cover.lrat" /dev/null /dev/null /dev/null \
            "$WORK/streams" Refused 1 ;;
      esac
      case $r in
        default) msg="must pass --root <its own package>.Generated" ;;
        twice) set -- "$@" --root Downstream.Generated --root Other.Generated
               msg="--root is given more than once" ;;
        *) set -- "$@" --root "$r"; msg="--root '$r' is not a dotted Lean module name" ;;
      esac
      out=$(lake exe "$exe" "$@" 2>&1); rc=$?
      if [ "$rc" -eq 1 ] && printf '%s' "$out" | grep -q -F -- "$msg"; then
        echo "ok    $exe root $r: $(printf '%s\n' "$out" | tail -1)"
      else
        echo "FAIL  $exe root $r: exit $rc, expected 1 and '$msg'; output:"
        printf '%s\n' "$out" | tail -5
        bad=1
      fi
    done
  done
  after=$(find . -path ./.lake -prune -o -type f -exec cksum {} + | sort; find . -path ./.lake -prune -o -print | sort)
  [ "$before" = "$after" ] || { echo "FAIL  files changed:"; diff <(echo "$before") <(echo "$after"); bad=1; }
  return $bad
}
export -f refuse_roots
export EX WORK
step "d. generators refuse bad roots" refuse_roots
expect_in "d. generators refuse bad roots" "ok    lratcatch-cover-stream root twice:"

# ---- e. a require with path = ...: worker-live.sh finds the renumbering tool ----
# A second project requires the dependency of the first one (already built,
# with lratcatch-compact-renumber from step c) with `path =`. Lake builds a
# path dependency in place, in its own .lake/build, which is neither of the
# two locations relative to the package root that worker-live.sh tries
# first; the generated script finds the tool in the directory of the
# generator.
Q=$WORK/PathDown
mkdir -p "$Q/PathDown"
cp "$DEP/lean-toolchain" "$Q/"
cat > "$Q/lakefile.toml" <<EOF
name = "PathDown"
defaultTargets = ["PathDown"]

[[require]]
name = "LRATCatcher"
path = "$P/$PKG"

[[lean_lib]]
name = "PathDown"
EOF
printf 'import LRATCatcher\n' > "$Q/PathDown.lean"
cd "$Q" || exit 1
W=PathDown/Generated/Php43Q/worker-live.sh
export W
step "e. path require: build" lake build lratcatch-compact-renumber lratcatch-cover-stream
step "e. path require: cover-stream --compact generate" lake exe lratcatch-cover-stream \
  "$P/$EX/base.cnf" "$P/$EX/cubes.icnf" "$P/$EX/cover.lrat" /dev/null /dev/null /dev/null \
  "$WORK/streamsq" Php43Q 1 --compact 1 --root PathDown.Generated
step "e. path require: worker finds the tool" renumber_found
expect_in "e. path require: worker finds the tool" \
  "RENUMBER=$(cd "$P/$PKG" && pwd -P)/.lake/build/bin/lratcatch-compact-renumber"

echo "$NSTEP steps, $((SECONDS - T0))s"
if [ -n "$FAILED" ]; then
  echo "FAILED steps (logs in $LOGD):" 1>&2
  printf '%s' "$FAILED" 1>&2
  exit 1
fi
cd / && rm -rf "${WORK:?}"
echo "ALL OK"
