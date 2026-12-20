# lrat-catcher

[![License: MIT](https://img.shields.io/badge/license-MIT-yellow.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](https://lean-lang.org/)

Import SAT solver certificates into Lean 4 as theorems, by reflection.

lrat-catcher is a standalone Lean 4 tool. It takes a DIMACS CNF formula together
with an LRAT unsatisfiability certificate from a SAT solver and produces a Lean
theorem stating that the formula is unsatisfiable. The certificate is checked
by the formally verified LRAT checker in Lean's standard library, run as
compiled native code via `native_decide`. This scales to certificates where
explicit proof-term reconstruction (such as Mathlib's `lrat_proof`) runs out of
memory. lrat-catcher supports the full RAT rule and composes cube-and-conquer
solver runs into a single unsatisfiability theorem.

There is no Mathlib dependency.

## Requirements

- **Lean 4**, version pinned by `lean-toolchain` (currently `v4.37.0`).
  Install [`elan`](https://github.com/leanprover/elan); `lake` fetches the
  toolchain on first build.
- **A SAT solver**, needed by the commands that run the solver at build time
  (`lrat_decide`, `lrat_stream`; for example `DecideTest`, `LeafBench`,
  `StreamCmdTest`). By default these use the
  [CaDiCaL](https://github.com/arminbiere/cadical) binary that ships with the
  Lean toolchain (the one `bv_decide` uses), so for these commands nothing
  needs installing. The bundled CaDiCaL is version 3.0.1 in Lean v4.37.0
  (2.1.2 in Lean v4.36.0). Set `LRATCATCHER_SOLVER` to the path of another
  solver binary to use it instead. Every other command, including the
  showcase tests, replays an existing `.lrat` file and needs no solver.
- **A system `cadical` on `PATH`**, needed by `scripts/stream_fifo.sh`.
  Without it the script exits with code 1 and the message
  `stream_fifo.sh: cadical not found in PATH`. `scripts/run_all_tests.sh`
  runs it as the step `stream_fifo.sh 1`, also with `--quick`, so without a
  system `cadical` that step fails and the run ends with exit code 1 and
  without `ALL OK`. A system `cadical` is also called by the generated
  `worker-live.sh` of `lratcatch-cover-stream` (the line `SOLVER="cadical"`
  of its configuration) and by the worked example `examples/schur4cc/run.sh`
  (`cadical` 3.x). `scripts/downstream_test.sh` uses `cadical` on `PATH` if
  there is one and the CaDiCaL of the Lean toolchain otherwise.
- **RAT steps on Lean v4.36.0 and v4.37.0.** In native mode, the core LRAT
  checker of Lean v4.36.0 (its sources are unchanged in v4.37.0) checks a RAT
  step several times more slowly than the one of v4.30.0
  (about 4 to 5 times per RAT step in a standalone reproduction); certificates
  without RAT steps are not affected. The cause and the fix are in Lean core
  ([lean4 issue 16731](https://github.com/leanprover/lean4/issues/16731),
  [pull request 16762](https://github.com/leanprover/lean4/pull/16762)); a
  later version of this library will move to a Lean release that contains the
  fix.

Certificates with extension variables, as CaDiCaL 3 produces with bounded
variable addition ("factoring", option `--factor`), are checked like any other:
the LRAT checker of Lean v4.36.0 and v4.37.0 has no variable bound (the checker
of earlier Lean versions had one and rejected them). `--no-factor` is therefore
optional and not passed: `lrat_decide` calls the solver with `--lrat
--no-binary` (an ASCII certificate), `lrat_stream` with `--lrat` only (the
solver's default format; the stream reader detects ASCII or binary from the
first byte). CaDiCaL 2.1.2 does not factor, and CaDiCaL 3.0.1, the version
bundled with Lean v4.37.0, factors only when `--factor` is given.
`LRATCatcher/Tests/FactorTest.lean` imports a certificate with extension
variables.

## Build

```sh
lake build                                # the library
lake build LRATCatcher.Tests.ReflectTest     # one worked example
```

`lake build` builds the library only. The worked examples are the modules in
`LRATCatcher/Tests/`, each built by name. The whole test set is run, one
process at a time, by

```sh
scripts/run_all_tests.sh           # prints one line per step, ends with ALL OK
scripts/run_all_tests.sh --quick   # the same without LeafBench
```

Both forms need a system `cadical` on `PATH` for the step
`stream_fifo.sh 1` (section "Requirements").

It runs `lake build`, then the test modules

```
ReflectTest CoverTest KernelTest DecideTest LeafBench SchurTest RamseyTest
ValidateTest StreamTest StreamCmdTest TwoStreamTest PresolveTest
StreamChainPadTest RatTest SnapshotEdgeTest FactorTest StreamAcceptsTest
StreamAuditTest NumeralInstanceTest StatementFidelityTest CommandValidateTest
RupTest EscapeTest StreamCheckCmdTest
```

and the root-level `StreamCnfTest.lean`, each with `lake lean FILE` (elaborated
afresh: a `lake build` of an unchanged module replays its cached result, and
certificate files are not Lake dependencies), and then the scripts below.
`TestSupport` and `InitSupport` in `LRATCatcher/Tests/` contain no tests of
their own: `StatementFidelityTest` imports both, `CommandValidateTest` imports
`TestSupport`. `StreamFifoTest` is run by `scripts/stream_fifo.sh`.
Each listed test module also builds with `lake build LRATCatcher.Tests.<Name>`
(the script builds them all in one call first); cases that cannot be compiled
to C on this Lean version (a hand-declared `_unsafe_rec` constant triggers a
compiler panic in C output) are in `scripts/soundness_tests.sh`
(`Tests/Negative/N15.lean`). The scripts:

```sh
scripts/soundness_tests.sh             # failed checks that end the Lean process, LRATCatcher/Tests/Negative/
scripts/soundness_tests.sh --selftest  # the runner reports wrong expectations as failures
scripts/stream_fifo.sh 1               # StreamFifoTest, certificate streamed through a FIFO
scripts/worker_exitcodes_test.sh       # exit codes of the generated worker-live.sh
scripts/downstream_test.sh             # a temporary project that depends on this checkout
```

`run_all_tests.sh` has 32 steps (31 with `--quick`) and prints their number
before `ALL OK`. `soundness_tests.sh` prints `64 cases`: 8 cases of the module
generators and 28 cases in each of its two modes (`lake env lean` and `lake
lean`). Among them are the negative controls of `+rup`
(`Tests/Negative/N16.lean`: forged and mismatched inputs, including constants
and a term `CNF.mk (List.map CNF.Clause.ofLiterals L).toArray` that differ
from their DIMACS file, RAT steps, chunk size 0, a
changed statement, `debug.skipKernelTC` set before a command) and
the kernel-mode commands under `-Ddebug.skipKernelTC=true` on the command line
(`Tests/Negative/N17.lean`).

`timeout` (GNU coreutils; on macOS, Homebrew's `coreutils` provides it) bounds
the steps of `run_all_tests.sh` and `downstream_test.sh`, the cases of
`soundness_tests.sh`, and the build and the generator run of
`worker_exitcodes_test.sh`. Without it these run unbounded, and
`downstream_test.sh` skips its runs of `worker-live.sh` and the build that
needs them. `stream_fifo.sh` bounds its runs without `timeout` by a watchdog of
its own. The generated `worker-live.sh` requires `timeout`: without it, the
first solver call fails and the worker exits 99 (requeue).

`scripts/soundness_tests.sh` is a required part of the test set, not an
optional extra. A failed stream check does not return to Lean (the process
exits with code 1, or the check does not finish), so its cases (and the input
validation of the module generators, which exit) cannot be written as a Lean
test module: an implementation that returned `true` or `false` on a failed
check instead of exiting would pass every test module and fail only there.
Rerun it on every new Lean toolchain: that the compiled stream check returns
`true` only after an accepting run, and otherwise does not return (*Failure*
in section "Streaming import"), is audited, not proved, and depends on what
the compiler does with its `unsafe` implementation (section "One-sided
acceptance" of `LRATCatcher/StreamImport.lean`).

`DecideTest`, `LeafBench` and `StreamCmdTest` invoke the solver at build time
(`LeafBench` solves PHP(10,9) and takes ~10 s); the others replay shipped
certificates. `StreamFifoTest` reads its certificate from the FIFO
`.lake/stream-test/cert.fifo` and fails without it by design;
`scripts/stream_fifo.sh` creates the FIFO and starts the system `cadical`
writing into it.
Time bounds of the scripts, in seconds: `STEP_TIMEOUT` (default 900) for each
step of `scripts/run_all_tests.sh` (1800 for `soundness_tests.sh`),
`CASE_TIMEOUT` (default 600) for each case of `scripts/soundness_tests.sh`,
both applied when `timeout` is installed, and `CHECK_TIMEOUT` (default 300)
for the checker of `scripts/stream_fifo.sh`, applied with `timeout` or,
without it, by the script's own watchdog.
Before a release, build and run the tests from a fresh clone: `.olean` files of
deleted modules in an old `.lake` directory can still be imported.

## Usage

Two commands import a certificate as a theorem. Put the command in a module
of your package and build it by name; `LRATCatcher/Tests/ReflectTest.lean`
is a ready-to-copy example. Inside the lrat-catcher checkout, a module under
`LRATCatcher/` works, and the paths below are relative to the root of the
checkout; in a project that depends on lrat-catcher, see
[Use from a downstream project](#use-from-a-downstream-project).

```lean
import LRATCatcher.Reflect

-- From files. Registers `tiny_cmd : (parseDimacs «...»).Unsat`;
-- the DIMACS string and the auditable parser are part of the statement.
lrat_reflect tiny_cmd "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

-- From a Lean-defined CNF (the verified-encoding form): no parser in the
-- statement. Here `myCnf` is the formula the certificate refutes.
def myCnf : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)], .ofLiterals [(0, false), (1, false)]] }

-- Registers `tiny_def_cmd : myCnf.Unsat`.
lrat_reflect_cnf tiny_def_cmd (myCnf) "LRATCatcher/Tests/tiny.lrat"
```

Each command registers an ordinary Lean theorem, so the result is usable as a
lemma in later proofs (here `tiny_def_cmd : myCnf.Unsat`):

```lean
example : myCnf.Unsat := tiny_def_cmd
```

The Schur and Ramsey showcases compose such an `Unsat` theorem with a verified
encoding to prove a statement about the original combinatorial problem.

Further commands, with worked examples under `LRATCatcher/Tests/`:

- `lrat_decide name "f.cnf"` runs the solver at build time, then imports the
  resulting certificate (`DecideTest.lean`).
- `lrat_cover_reflect` and `lrat_cover_reflect_cnf` combine per-cube
  refutations with a cover certificate into a single `Unsat` theorem, the
  cube-and-conquer path (`CoverTest.lean`). For runs with many cubes, build the
  per-cube refutations in parallel with `lratcatch-cover-parallel` (see
  [Parallel cube-and-conquer](#parallel-cube-and-conquer)).

`lrat_reflect`, `lrat_reflect_cnf` and `lrat_decide` have a `+kernel`
variant, for example `lrat_decide +kernel name "f.cnf"` (see Trust base).
`lrat_reflect` and `lrat_reflect_cnf` also have a `+rup` variant (next
subsection). Certificate paths are relative to the directory where `lake`
runs, which is the package root.

### Kernel mode for RUP certificates (`+rup`)

With `lrat_reflect +rup` and `lrat_reflect_cnf +rup`, a certificate without
RAT steps is checked in the Lean kernel alone, as with `+kernel`, by a second
checker (`LRATCatcher/Rup.lean`, commands in `LRATCatcher/RupCmd.lean`) that
needs far less memory on large certificates (measurements below). Two
examples from `LRATCatcher/Tests/RupTest.lean`, where `phpCnf` is defined:

```lean
import LRATCatcher.RupCmd

-- File mode, chunks of 5 steps. Registers `php54_file` with the statement
-- that `lrat_reflect +kernel` gives for the same file.
lrat_reflect +rup php54_file "LRATCatcher/Tests/php54.cnf" "LRATCatcher/Tests/php54.lrat" 5

-- Term mode, one chunk of up to 1000 steps. Registers `php54_gen : (phpCnf 4).Unsat`.
lrat_reflect_cnf +rup php54_gen (phpCnf 4) "LRATCatcher/Tests/php54.cnf"
  "LRATCatcher/Tests/php54.lrat" 1000
```

The syntax is `lrat_reflect +rup name "f.cnf" "f.lrat" [chunk]` and
`lrat_reflect_cnf +rup name (cnfTerm) "f.cnf" "f.lrat" [chunk]`.

- **Statement, file mode.** `name : «cnf as a literal term».Unsat`, the same
  statement as `lrat_reflect +kernel` on the same file. It is compared with
  the `Expr` built from the file content, as for the other commands whose
  statement is determined by a file (see Trust base).
- **Statement, term mode.** `name : cnfTerm.Unsat` for the user's term, as
  with `lrat_reflect_cnf +kernel`. The term must be a closed `CNF Nat` term
  whose clauses the kernel can compute, for example `phpCnf 4`. For a term
  whose reduction gets stuck, for example behind an opaque constant, the
  input check fails. The DIMACS file is not part of the statement: the
  clause table is computed from it, and the table is compared with the term
  in the kernel, slot by slot (`name.inp`, below). If the elaborated term is
  literally of the form `CNF.mk (List.map CNF.Clause.ofLiterals L).toArray`,
  the list `L` is compared with the table, and the statement is obtained by
  `cnf_unsat_of`. Any other term is compared through `litLists cnfTerm`, and
  the statement is obtained by `unsat_of_literals`. The match is syntactic:
  nothing is unfolded outside the kernel. Clause `i` of the term and clause
  `i` of the file must have the same set of literals, and the file must have
  as many clauses as the term. Literal order and repeated literals are not
  compared. With a file that differs from the term in this sense, the command
  fails. If the certificate fits the file, the failure is in the input check,
  and its error is ``lrat_reflect_cnf +rup: the clauses of the term, as sets
  of literals slot by slot, do not agree with the clauses of "f.cnf" (or
  their number differs): the kernel check of `name.inp` failed``. This
  message is given for every rejection of `name.inp` as an application type
  mismatch, so it names the likely cause: a term whose reduction gets stuck
  in the kernel is reported the same way. If the certificate does not fit the
  file, the command fails earlier, while the certificate is prepared, with
  another error (for example a hint that is not an earlier clause id). The
  statement of the final theorem is compared with the statement of
  `name.unsat` (below), which was checked by the kernel.
- **Chunks.** The certificate is renumbered (input clauses keep slots
  `0 … m-1`, the added clauses follow in order), its deletions are dropped,
  and each hint up to the first one that gives a conflict is annotated with
  the atom it sets. The conflicting hint gets the annotation 0, and the hints
  after it in the same step are dropped. This preparation is not
  trusted: the final theorem holds for whatever table, steps and annotations
  are supplied (`unsat_of_input`). The steps are checked in chunks of `chunk`
  steps, default 250, each chunk a separate kernel-checked theorem. A chunk
  size of 0 is an error.
- **RUP steps only.** A RAT step before the first empty clause is an error.
  Use `+kernel` for such certificates. Actions after the first empty clause
  are ignored, as in `+kernel`.
- **Auxiliary constants.** A run adds, under `name` and in this order:
  `name.tree` (the clause table),
  `name.inp : (inputM name.tree 0 cls && cls.length == m) = true` (`m` the
  number of clauses of the file), `name.s<i>` (the steps of chunk `i`, from
  `i = 0`), `name.ok<i> : stepsM name.tree k_i name.s<i> = true`,
  `name.steps` (the chunks appended), `name.refute` (by `unsat_of_input`, a
  public result with the list `cls` described below) and `name.unsat`, the
  statement. Each constant is checked by the kernel when it is added, before
  the next one, with `debug.skipKernelTC` set to false. Each of these names
  must be new, also as a private name, before anything is added. The theorem
  `name` is then added with the proof `name.unsat` and passes the statement
  and axiom checks of kernel mode (see Trust base). On a thrown error none of
  these constants remains. An error that is only logged (a warning of the
  DIMACS validation under `warningAsError`) does not undo the command.

For downstream use, the lemmas behind the final step are public, in the
namespace `LRATCatcher.Rup` (`CNF` is `Std.Sat.CNF`):

```lean
theorem unsat_of_input {cls : List (List (Nat × Bool))} {t : MTree}
    {steps : List (List (Nat × Nat))} {m e : Nat}
    (hin : (inputM t 0 cls && cls.length == m) = true) (hst : stepsM t m steps = true)
    (he : e < m + steps.length) (hget : t.get e = some (0, 0)) :
    ¬ ∃ a : Nat → Bool, ∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2

theorem unsat_of_parts {cls : List (List (Nat × Bool))} {t : MTree}
    {steps : List (List (Nat × Nat))} {e : Nat}
    (hin : inputM t 0 cls = true) (hst : stepsM t cls.length steps = true)
    (he : e < cls.length + steps.length) (hget : t.get e = some (0, 0)) :
    ¬ ∃ a : Nat → Bool, ∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2

theorem cnf_unsat_of {cls : List (List (Nat × Bool))}
    (h : ¬ ∃ a : Nat → Bool, ∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2) :
    (CNF.mk (cls.map CNF.Clause.ofLiterals).toArray).Unsat

theorem unsat_of_literals {f : CNF Nat}
    (h : ¬ ∃ a : Nat → Bool, ∀ c ∈ litLists f, ∃ l ∈ c, a l.1 = l.2) : f.Unsat
```

`unsat_of_input` is `unsat_of_parts` with the input check and the number `m`
of input clauses in one hypothesis, the form `name.inp` has. The statement of
file mode, and of term mode for a term of the list form, is obtained by
`cnf_unsat_of`. For any other term it is obtained by `unsat_of_literals`
(`litLists f` is the list of the literal lists of the clauses of `f`). The
chunk theorems are composed by `stepsM_append_of`.

Besides the theorem `name`, a run gives the public result `name.refute`,
whose name and statement form are kept in later versions of the library:

```lean
name.refute : ¬ ∃ a : Nat → Bool, ∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2
```

In file mode `cls` is the list of the literal lists of the file's clauses
(pairs `(v, b)`, atom `v` is DIMACS variable `v + 1`). In term mode `cls` is
`L` for a term that is literally
`CNF.mk (List.map CNF.Clause.ofLiterals L).toArray`, and `litLists cnfTerm`
for any other term. The list form is recognized by the shape of the
elaborated term only: a term of another shape, a constant whose definition
has the list form included, gets the `litLists` form, and a downstream
theorem that expects the plain statement about `L` then in general does not
typecheck. A project whose formula is a Lean function with values in
`List (List (Nat × Bool))`, and whose own satisfiability predicate is
`∃ a, ∀ c ∈ F, ∃ l ∈ c, a l.1 = l.2`, passes its formula in the list form
and closes its statement with `name.refute`:

```lean
lrat_reflect_cnf +rup k
  (Std.Sat.CNF.mk (List.map Std.Sat.CNF.Clause.ofLiterals (gen data)).toArray)
  "k.cnf" "k.lrat"

theorem gen_unsat : ¬ ∃ a : Nat → Bool, ∀ c ∈ gen data, ∃ l ∈ c, a l.1 = l.2 :=
  k.refute
```

In term mode, state the formula at the command in the list form, for
example `(CNF.mk (List.map CNF.Clause.ofLiterals (clauses 9)).toArray)` with
a function `clauses` that returns the literal lists, rather than through a
constant of type `CNF Nat` (`tiny_list_rup` in `RupTest.lean` is an example
of the list form). For a constant, the clauses are read back in the
kernel through `CNF.Clause.literals`. On a generated formula with 1,231
variables and 4,604 clauses (certificate checked in 2 chunks of 1,000, no
Mathlib, load average about 3), the list form took 12.3 s at a peak of
3.31 GB, and the same formula behind a constant of type `CNF Nat` took 20.9 s
at a peak of 6.34 GB.

*Measured limits.* On one instance with 853 variables and 2,213 clauses,
whose certificate has 1,249 additions, checking with `lrat_reflect +kernel`
needed 3.45 GB of memory for the first 25 additions, 5.18 GB for 50 and
9.85 GB for 100, that is 68 to 94 MB for each further addition. At this rate
the whole certificate is out of reach on a machine with 32 GB. With
`lrat_reflect +rup` and chunks of 250, the whole certificate was checked in
about 9 s at a peak of 1.74 GB, on an Apple machine at a load average of
about 4 (15 s at a load average of 10). In a project that also imports
Mathlib, a second instance with 754 variables and 6,052 clauses, whose
certificate has 19,964 additions, was checked with chunks of 1,000 in 97 s at
a peak of 5.85 GB (one run; the Mathlib import alone accounts for about
2.6 GB). The cost of `+rup` grows with the largest variable: the two masks
of a clause have one bit per atom up to its largest atom. So the size of
`name.tree` grows with (number of clauses) × (largest variable), and the
kernel's work per hint grows with the width of the masks (up to the largest
variable) plus a lookup in the table along one path, whose depth is
logarithmic in the number of slots. The largest atom is bounded as well. On
Lean v4.37.0 in the default configuration, `2 ^ 16777216` was evaluated in
the kernel and `2 ^ 16777217` was refused, so atoms up to
`v = 2 ^ 24 = 16,777,216` are possible (atom `v` is DIMACS variable `v + 1`).
For a formula with a larger atom the command fails with the kernel error "the
kernel refused to evaluate `Nat.pow` because the result would exceed the
maximum numeral size". The message names the environment variable
`LEAN_NAT_MAX_SIZE`; its effect on the bound was not tested.

## Parallel cube-and-conquer

`lrat_cover_reflect` refutes every leaf in one `native_decide`, which runs the
leaves sequentially. For runs with many cubes, `lratcatch-cover-parallel` instead
emits one independent Lean module per cube (or per chunk of cubes) plus a final
module that composes them with the proved cover combinator — no extra
`native_decide` — so the per-cube refutations build concurrently under `lake`:

```sh
lake exe lratcatch-cover-parallel base.cnf cubes.icnf outdir/leaf cover.lrat Name [chunkSize]
bash LRATCatcher/Generated/Name/build.sh   # from the package root; builds in parallel, retries failures
```

This writes `LRATCatcher/Generated/Name/{Base,Chunk*,Cover,Main,build.sh}`. `Main`
proves `(parseDimacs «base»).Unsat` — the same trusted statement as
`lrat_cover_reflect` — with one `native_decide` axiom per chunk plus one for the
cover. Leaf certificate `i` is read from `{leafPrefix}{i}.lrat` in the cube order
of the iCNF file; produce the cubes with any cube-and-conquer cuber and the
per-leaf and cover certificates with your solver (cubing itself is outside
lrat-catcher's scope).

`chunkSize` defaults to `1` (one cube per module), which maximizes parallelism
and is the recommended default; larger values trade parallelism for fewer, larger
modules. `build.sh` retries on failure — because `lake` is incremental, a retry
rebuilds only the modules that failed, so a transient single-module failure does
not sink the whole build. The one hard limit is per-leaf: a single leaf
certificate must fit in memory under `native_decide`; if a cube is too coarse for
that, split it further (re-cube).

For very large runs the certificates need not all be on disk at once: the
optional `--part` flag emits the shared modules (`--part shared`) and chunk
ranges (`--part LO:HI`) in separate invocations, so a driver can copy a wave
of certificates in, embed them, delete them, and build — the transient
certificate footprint stays bounded by the wave size (all invocations must
use the same cube file and `chunkSize`).

## Streaming import (large certificates)

A monolithic `native_decide` over a whole certificate needs roughly an order
of magnitude more memory than the certificate's size. For certificates where
that is too much, the resumable checker (`LRATCatcher/Stream.lean`) splits
one certificate into chunks whose intermediate checker states cross module
boundaries as plain-data snapshots, and composes the per-chunk checks with
proved lemmas. Memory is then bounded by the chunk size plus the checker's
clause array. That array keeps one slot per clause id ever allocated, so on
long certificates it still grows with the largest id even though almost every
clause has been deleted; the compaction described below removes that growth:
the clause array then holds the clauses live at the last compaction plus those
added since (at most `K` blocks), besides the reader's input buffers.

```sh
lake exe lratcatch-stream-gen chunk base.cnf cert.lrat Name chunkLines [--delete-cert]
bash LRATCatcher/Generated/Name/build.sh
```

`Main` proves `base.Unsat` for `base := parseDimacs «base.cnf contents»`, with
one `native_decide` axiom per chunk. The generator streams the certificate
(one chunk in memory), runs the full check while splitting — an invalid
certificate fails at generation, not at build time — and with `--delete-cert`
removes the certificate file afterwards: the emitted modules carry the
evidence.

**Zero-storage streaming.** The `lrat_stream` command checks a certificate
that is never stored at all — the solver runs at elaboration time and its
LRAT output is checked as it streams through a FIFO:

```lean
lrat_stream php_unsat "examples/php43/base.cnf"
```

The resulting `.olean` carries the theorem but no replayable evidence —
rebuilding re-runs the solver.

*Trust.* The commands prove `streamAcceptsAt path cnf fuel = true` (or
`streamAcceptsAtC`, compacting) by one `native_decide`. It is defined
classically as "some feed passes the verified check `checkStreamCnf`", and
`streamAcceptsAt_sound` turns it into `cnf.Unsat`; `path` does not occur in the
value. The path argument has no logical meaning (two paths give definitionally
equal terms), and for `lrat_stream` the axiom contains a temporary FIFO path,
so the `.olean` of such a module differs from build to build. The output of
the stream reader is not trusted: any sequence of blocks
is a feed (only the reader's memory safety rests on the runtime). Trusted
beyond the kernel: the compiler and runtime on pure code; the `implemented_by`
wiring (the implementation runs the `IO` term `streamCheck` on its own
arguments, which runs the loop `streamLoopM` on the stream, returns `true`
only when that run gives `.ok (.ok ())`, and has no path that returns
`false`); and one premise that is not proved. `streamAcceptsAt` and
`streamAcceptsAtC` are the only `implemented_by` declarations in the library's
own modules
(`LRATCatcher/Tests/StreamAuditTest.lean`); core and Std code reachable from
the checker contains `implemented_by` and `extern` primitives of its own, which
belong to the trusted compiler and runtime. The loop is one definition,
generic in the monad; its run in `Id` is proved equal to the verified check
(`streamLoopM_checkStreamCnf`, `streamLoopM_checkStreamCnfC`), and if the `IO`
term `streamCheck cnf path fuel none` has the value `.ok (.ok ())` on some
world, some feed passes the verified check (`streamCheck_checkStreamCnf`,
`streamCheck_checkStreamCnfC`; for the loop, `streamLoopM_est` holds for every
reader and world). The premise that is not proved: the compiled code computes
the value of the `IO` term (compiler and runtime, with the reader's primitives
interpreted as some state transformer on the world token). The
implementations of `streamAcceptsAt` and `streamAcceptsAtC` keep no state
between evaluations: each evaluation opens the stream at `path` anew.
Details: the module docstring of `LRATCatcher/StreamImport.lean`.

*Failure.* In stream mode (`lrat_stream`, `lrat_stream_cnf`,
`lrat_stream_cnf_compact`) a failed check is not reported as an error of the
command. The Lean process exits with code 1 and a message on stderr naming
the path and the reason (a satisfiable input, a missing, truncated or invalid
stream), or it does not finish (a FIFO that no writer opens, or whose writer
stops sending without closing it; an ASCII stream without line ends). No
theorem and no `.olean` are produced, and the rest of the module is not
elaborated. In an editor the Lean file worker ends and the message goes to
the language server's log. `lrat_stream` creates its FIFO in a new directory
in the system temporary directory (`TMPDIR`, default `/tmp`); after a failed
check that directory is left behind. `lrat_decide` writes its certificate to
such a directory as well.

To find the reason, run the diagnostic command on the same formula and stream
(a file; a FIFO is consumed by each read, so feed it again):

```lean
lrat_stream_check (t) "path"                 -- the check of lrat_stream_cnf
lrat_stream_check_compact (t) "path" K       -- the check of lrat_stream_cnf_compact
lrat_stream_check_file "base.cnf" "path" [K] -- the formula from a DIMACS file
```

It is diagnostic only: it proves nothing, adds nothing to the environment and
does not end the process. It runs the same reader and the same loop
`streamLoopM` as the import, as an ordinary evaluation (`#eval`, compiled code
for `t`), and reports `accepted: N blocks` as information or the reason as an
error at the command. For a regular file a second read finds the first failing
action (block and action index from 0, line for ASCII) or the end of the
stream or the malformed data, and the first clause id that is not the
position the checker gives the clause. The second read costs about one more
pass over the certificate up to the failing block (none for a binary stream
that ended), so a failed check takes at most about twice as long as the check
itself. For example, `examples/php43/leaf1.lrat` with the last hint of line 9
removed:

```
error: lrat_stream_check: stream check failed (leaf1.hint9.lrat): block 0 rejected by the checker
reader: ASCII, 4096 lines per block, 1 block read
first failing action: block 0, action 8 (line 9): RUP addition of clause 28: literals [-3], hints [24, 26, 18, 20, 3, 5]
```

and a certificate checked with compaction that is not renumbered:

```
error: lrat_stream_check_compact: stream check failed (leaf1.pad.lrat): block 1 rejected by the checker
reader: ASCII, 4096 lines per block, compaction every 1 block, 2 blocks read
first failing action: block 1, action 0 (line 4097): RUP addition of clause 24: literals [-4], hints [1, 6]
first clause id that is not the checker's position: block 1, action 0 (line 4097): clause id 24, position 23
the certificate looks not renumbered for k = 1 and block size 4096 (lratcatch-compact-renumber)
```

More cases: `LRATCatcher/Tests/StreamCheckCmdTest.lean`.

**Downstream stream commands.** A project that defines its own streaming
command should use `elabStreamImport` from `LRATCatcher/StreamImport.lean`
(the theorem `streamAcceptsAt_sound path t streamFuel (by native_decide)`,
elaborated synchronously without a heartbeat limit) instead of copying the
pattern. `lrat_stream_cnf` and `lrat_stream_cnf_compact` are built from it.

**Compaction (memory bounded by the live clauses).** `lrat_stream_cnf_compact name
(cnf) "path" K` and `lratcatch-cover-stream --compact K` check a stream with
`checkStreamCnfC`, which every `K` feed blocks drops the deleted slots from
the clause array and shifts the live clauses down (`compactSnapshot`; the
clause list is preserved, `toCNF_restoreD_compactSnapshot_serialize`). The
certificate must then carry ids and hints renumbered to the compacted
positions: `lratcatch-compact-renumber base.cnf in.lrat out.lrat K` does this
streaming, line by line, with the same `K` and block size (`-` for
stdin/stdout, so it sits in a `zstd` pipeline). `K` is part of the checked
statement; `K = 0` disables compaction (no renumbering needed). Between two
compactions the clause array grows by the clauses of up to `K` blocks, and the
reader holds one block and its input buffer (up to 1 MB per read in binary
mode), so memory follows the live clauses only up to these terms. A wrong renumbering cannot establish a false refutation: it may make
the check fail, or it may describe another valid deduction, which the check then
accepts.

The block size of the stream reader is set by the environment variable
`LRATCATCHER_STREAM_BLOCK`: lines (ASCII) or actions (binary) per block,
default 4096 (also when the variable is unset, `0` or not a number). It does
not affect soundness, since every block is checked. The compacting commands
need the block size with which the certificate was renumbered
(`lratcatch-compact-renumber --block B`, default 4096); with `--compact`, the
generated `worker-live.sh` exports the value it passes to the renumbering
tool.

A related tool, `lratcatch-normalize base.cnf in.lrat out.lrat`, rewrites
certificates whose addition ids have gaps (as `drat-trim -L` produces) to the
dense numbering the core checker expects.

**Certified presolve.** A simplification run of the solver
(`cadical -P4 -c 0 -d 0 --lrat --no-binary --no-factor F.cnf deriv.lrat`)
yields an LRAT *derivation* F ⊢ F′ without the empty clause. Here F ⊢ F′
means refutation transfer: a refutation of F′ gives one of F (with RAT steps,
F need not entail F′). `derive` mode checks it once and externalizes the
derived formula:

```sh
lake exe lratcatch-stream-gen derive base.cnf deriv.lrat Name chunkLines
```

This emits `fprime.cnf` (the derived formula, original variable names) for
cubing and solving, plus a proved transfer theorem
`deriv_transfer : (externSnap snapM).Unsat → base.Unsat`, where `snapM` is the
snapshot after the last of the `M` chunks (module `SnapM`); refute the derived
formula with the cube-and-conquer machinery (`lrat_cover_reflect_cnf` on the
`externSnap` term, or `lratcatch-cover-parallel`) and compose. The derivation
is checked once, not per leaf. `LRATCatcher/Tests/PresolveTest.lean` is a
complete worked example.

## Trust base

- **Native mode** (default): the Lean kernel and the compiler. Each imported
  theorem carries one `native_decide` axiom, visible under `#print axioms`.
- **Kernel mode** (`+kernel`, `+rup`): the Lean kernel alone. The axiom
  check (below) rejects every axiom whose name has a `_native` component or
  is one of the global native-evaluation axioms of earlier Lean versions
  (`Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`; none of
  them exists in Lean v4.37.0), also when a constant of the statement uses
  it, and allows the standard axioms and the other axioms of the constants of
  the statement, in every mode. So `lrat_reflect +kernel`, `lrat_reflect +rup`
  and `lrat_decide +kernel`, whose statement is a CNF literal of core
  constants, use no native evaluation; for `lrat_reflect_cnf +kernel` and
  `lrat_reflect_cnf +rup` this holds only up to what the constants of the
  user's statement carry (an axiom of theirs is allowed, also one of native
  evaluation under a name the check does not know). Kernel mode is slower
  than native mode. In file mode (`lrat_reflect +kernel`,
  `lrat_decide +kernel`, `lrat_reflect +rup`) the CNF is embedded as a
  literal term (clauses as `CNF.Clause.ofLiterals [...]`). In term mode
  (`lrat_reflect_cnf +kernel`, `lrat_reflect_cnf +rup`) the statement
  contains the user's term. The checker
  of `+kernel` (`LRATCatcher.checkKernel`, full RAT) has its own soundness
  proof against the CNF lemmas of Lean core. It is designed after the native
  checker; agreement is tested, not proved, and it accepts some certificates
  the native checker rejects (a hint clause containing an atom in both
  polarities; see `LRATCatcher/Kernel.lean`). The checker of `+rup`
  (`LRATCatcher/Rup.lean`, RUP steps only) has its own soundness proof as
  well (`unsat_of_parts`, section
  [Kernel mode for RUP certificates](#kernel-mode-for-rup-certificates-rup)).
  Use kernel mode as a trust dial.

In every mode the trusted statement contains the DIMACS parser, the CNF, or
both, so the theorem says exactly what the input files say.

With the option `debug.skipKernelTC` set, declarations are added without the
kernel's type check, so a kernel-mode proof of a false statement would be
accepted. The kernel-mode commands (`+kernel` and `+rup`) therefore fail when
the option is set in the options in effect at the command: a `set_option …
in` before the command, a `set_option` earlier in the file, or
`-Ddebug.skipKernelTC=true` on the command line (`Tests/Negative/N16.lean`,
`Tests/Negative/N17.lean`). A known gap: a user macro that rewrites the
`theorem` command generated by `lrat_reflect +kernel`, `lrat_reflect_cnf
+kernel` or `lrat_decide +kernel` so that it sets the option inside it is not
detected, and the declarations of that command are then not checked by the
kernel. With `+rup`, the same macro can switch off the kernel check of the
final theorem `name`, whose proof is then not checked. The proposition is
still established: `name.unsat` is added and checked by the kernel outside
user syntax with the option forced off, and the type of `name` is compared
with the type of `name.unsat`. Not protected is the value of `name` itself.

Commands whose statement is determined by a file or by numbers (`lrat_reflect`
in all three modes, `lrat_decide` in both modes, `lrat_cover_reflect`,
`lrat_stream`, `schur_lrat`, `ramsey_lrat`) elaborate the theorem at the use site and then
compare its declared type with an `Expr` built without elaboration from the
file content and the numbers (`elabTheoremChecked` in
`LRATCatcher/Reflect.lean`; syntactic equality, not definitional equality). If
an instance, notation, macro or elaborator in scope changed the statement (for
example a `macro_rules` for a numeral or for the DIMACS string literal), the
command fails and the theorem is not added
(`LRATCatcher/Tests/StatementFidelityTest.lean`,
`LRATCatcher/Tests/NumeralInstanceTest.lean`). The guarantee is about the
file content the command reads and the arguments that reach its elaborator: a
user macro on the whole command rewrites the arguments before the library sees
them and is outside any check inside the command (a `macro_rules` that rewrites
`schur_lrat x 3 13 "f.lrat"` to `schur_lrat x 3 14 "f.lrat"` makes the written
invocation add `x : ¬ hasKSchurFreeColoring 3 14`). The check does not explain the
constants of the statement: a reader must still know `parseDimacs`,
`CNF.Unsat` and the predicates of `schur_lrat` and `ramsey_lrat`. Commands that
take a user term (`lrat_reflect_cnf`, `lrat_cover_reflect_cnf`,
`lrat_stream_cnf`, `lrat_stream_cnf_compact`) state the theorem about what that
term elaborates to in the context of use, instances, notation, macros and open
namespaces included; `K` of `lrat_stream_cnf_compact` is an input of the check,
not part of the statement. For `lrat_reflect_cnf +rup` the declared type is
also compared with the statement checked by the kernel for `name.unsat`,
which contains the same elaborated term. In case of doubt, read a statement with `#print` or
`set_option pp.explicit true`.

Every command, those that take a user term included, also checks the axioms of
the theorem it added, as the kernel accepted it (`elabTheoremGuarded`; it
waits for an asynchronously elaborated proof): no `sorryAx`; otherwise only
`propext`, `Classical.choice`, `Quot.sound`, the native-evaluation axioms that
the command itself added for this theorem (named
`<name>._native.<tactic>.ax_<i>…`, of type `e = true`; none in kernel mode),
and the axioms of the constants of a user-given statement (in kernel
mode without native-evaluation axioms, see Trust base). A proof
replaced by `sorry` (option `debug.proofAsSorry`, a syntax handler that rewrites
the `native_decide` or `decide +kernel` tactic) or one that uses another axiom
makes the command fail; the theorem is not added, and the environment, the
scopes and the cached `maxRecDepth` are restored (`StatementFidelityTest`,
`Tests/Negative/N14.lean`). The own native-evaluation axioms are recognized
also when the command is invoked from a user macro (the theorem name then has
macro scopes).
Not covered: the axioms of the constants of a user-given statement are allowed
as they are, except in kernel mode: there the check rejects also among them
every axiom with a `_native` name component and the three global
native-evaluation axioms listed under Trust base (a native-evaluation axiom
under another name passes). `#print axioms` lists the axioms of any theorem.

Generated modules (`lratcatch-stream-gen`, `lratcatch-cover-stream`,
`lratcatch-cover-parallel`) are elaborated in the context of their imports,
with `--import` modules included. Their final theorem states `base.Unsat` for
`base` as defined in the generated `Base` module. A base given as a DIMACS
file is defined there by `lrat_dimacs_def base "«file contents»"`, which
elaborates `def base : CNF Nat := LRATCatcher.parseDimacs "…"` and checks
that its value is the `Expr` of `parseDimacs` applied to the text that reaches
the command; a string-literal handler of an imported module makes it fail
instead of changing the formula (`StatementFidelityTest`, section
`Generated`). It also requires a safe, computable definition without
`implemented_by`, `extern`, `export`, `init`, `builtin_init`, a `csimp` rule
or a constant `base._unsafe_rec` (which the code generator compiles in place
of `base`), and that the command added no declaration other than `base`, so
that native evaluation of propositions about `base` runs its definition
(sections `Attrs`, `InitRec`). The generators escape the embedded text (`"`,
`\`, CR, tab and the other control characters), so the string literal is the
file content byte for byte, CR LF line ends included (`Tests/EscapeTest.lean`).
`lrat_dimacs_def` ties `base` to the text embedded in the generated
`Base.lean`, not to the CNF file on disk that was given to the solver: whoever
relies on the theorem compares the embedded text with the intended file. For
example, after `lake build LRATCatcher.Generated.Name.Base`, the file

```lean
import LRATCatcher.Generated.Name.Base
#eval show Lean.MetaM Unit from do
  let some (.app _ (.lit (.strVal s))) := (← Lean.getConstInfo `LRATCatcher.Generated.Name.base).value?
    | throwError "base is not parseDimacs of a string literal"
  unless s == (← IO.FS.readFile "base.cnf") do throwError "the embedded text differs from the file"
```

run with `lake env lean FILE` from the package root ends with an error if the
text differs from `base.cnf`, and prints nothing otherwise.
A base given by `--base-term` or `--chain-prev` is a user term and is not
checked; a reader inspects its definition.

The final theorem `base_unsat` of `Main` is an ordinary `theorem`; the
generated `Main` ends with `lrat_assert_unsat base_unsat base`, which adds
nothing and fails unless `base_unsat` is a theorem of type
`Std.Sat.CNF.Unsat base` (the `Expr`), its axioms are the standard ones, axioms
of `base` (of a user base term), and native-evaluation axioms of theorems of
the generated module set (modules under the root of `Main`'s module), with no
`sorryAx`, and `base` has none of the code replacements just listed. A
native-evaluation axiom must have the name `<owner>._native.<tactic>.ax_<i>…`
(the owner is read up to the last `_native` component, so a theorem in a
namespace `_native` is found), the type `e = true`, and an owner theorem of the
module set whose proof mentions it. This is a plausibility check, not
provenance: an axiom declared with this name, type and use passes.

The intermediate theorems of the generated modules (chunk, step, leaf, cover
and `cubes_eq` theorems) are ordinary `theorem … := … (by native_decide)`
declarations, not commands of the library, and are not checked one by one. The
final check covers them through `base_unsat`: its axioms are collected
transitively, so a `sorry`, a user axiom or a native-evaluation axiom from
outside the module set in any of them makes `lrat_assert_unsat` fail. It does
not show that a native-evaluation axiom came from an evaluation, nor anything
about declarations that `base_unsat` does not use. In derive mode
(`lratcatch-stream-gen derive`) the final theorem `deriv_transfer` is an
implication and is not checked by `lrat_assert_unsat`.

What the checks guarantee, in short:

- **Statement**: for the commands determined by a file or by numbers, the
  statement is the `Expr` built from the file content and the arguments that
  reach the command.
- **Axioms**: every theorem a command adds has no `sorryAx` and only the
  standard axioms, the command's own native-evaluation axioms (none in kernel
  mode) and the axioms of the constants of its statement (in kernel mode
  without the native-evaluation axioms that the check recognizes).
- **Base definition**: `lrat_dimacs_def` defines `parseDimacs` of the given
  text as an ordinary definition whose compiled code is its definition.
- **Final theorem of generated modules**: `lrat_assert_unsat` checks its
  statement, its axioms and the code replacements of `base`.

The checks protect against what the context of use can do by ordinary means:
instances, notation, coercions, macros and elaborators acting on the syntax
the commands generate, options that replace proofs (`debug.proofAsSorry`), and
attributes on the generated definition. They are not a sandbox. A file that
runs its own meta code (an elaborator calling `addDecl` or `modifyEnv`, an
attribute handler, `initialize`, `#eval` of a command), declares axioms, or
installs compiled-code replacements (`implemented_by`, `extern`, `export`,
`csimp`, `init`, a constant `c._unsafe_rec`) for constants its statements or
proofs mention can make native evaluation compute something other than the
kernel term, as with `native_decide` in plain Lean; an axiom that such code
adds under the name of a native-evaluation axiom counts as one. A macro on a
whole command is outside the checks as well (see above). With Lean's public
meta API (`Environment.addDeclCore` with `doCheck := false`), declarations
can be added from any file without the kernel's check. The library has no
guard against that, in any of its commands. The reader of a
development therefore checks its imports and non-generated files for such
declarations, for example with

    grep -rnwE 'axiom|implemented_by|extern|export|csimp|init|builtin_init|initialize|builtin_initialize|_unsafe_rec|addDecl|addDeclCore|modifyEnv|elab|elab_rules|macro|macro_rules|run_cmd|run_elab|run_meta|#eval|unsafe' --include='*.lean' DIR

Certificate files are read at elaboration time and are not tracked as Lake
build dependencies, so after editing a `.cnf` or `.lrat`, `lake build`
replays the cached `.olean` without reading the new file. To re-check and
update the build, make any content change to the importing `.lean` file (e.g.
edit a comment) and run `lake build`. `touch` is *not* sufficient: Lake
decides up-to-dateness by content hash. `lake lean <file>` builds the imports
and re-checks the file with the precompiled library loaded (`lake env lean
<file>` also re-checks, but runs the project's code in the interpreter);
neither writes an `.olean`, so a later `lake build` still replays the old
result.

## Changes for downstream users

Version 0.4.0 (tag `v0.4.0`), relative to version 0.3.2:

- **Lean version.** Lean v4.37.0 (version 0.3.x: v4.36.0). The CaDiCaL
  binary bundled with the toolchain, the default solver of `lrat_decide` and
  `lrat_stream`, changed with it (section "Requirements").
- **New kernel mode `+rup`.** With `lrat_reflect +rup name "f.cnf" "f.lrat"
  [chunk]` and `lrat_reflect_cnf +rup name (cnfTerm) "f.cnf" "f.lrat"
  [chunk]`, RUP-only certificates are checked in the kernel in chunks, with
  the statements of `+kernel` (section
  [Kernel mode for RUP certificates](#kernel-mode-for-rup-certificates-rup)).
  New modules `LRATCatcher.Rup` and `LRATCatcher.RupCmd`, both imported by
  `LRATCatcher`.
- **Kernel mode refuses `debug.skipKernelTC`.** A `+kernel` or `+rup`
  command fails when the option `debug.skipKernelTC` is set in the options in
  effect at the command, also from the command line (section "Trust base").
  The error is ``<cmd>: the option `debug.skipKernelTC` is set: with it the
  kernel adds declarations without checking them, so kernel mode does not
  run; the theorem was not added``.
- **Tests.** `RupTest` in `scripts/run_all_tests.sh`, and
  `Tests/Negative/N16.lean` and `N17.lean` in `scripts/soundness_tests.sh`
  (section "Build").

Version 0.3.2 (tag `v0.3.2`), relative to version 0.3.1:

- **Renumbering tool and `timeout`.** With `--compact`, the generated
  `worker-live.sh` also looks for `lratcatch-compact-renumber` in the directory
  of `lratcatch-cover-stream` when it generated the script (an absolute path
  written into the script), so it finds the tool when lrat-catcher is required
  with `path = ...`; regenerate the scripts. `scripts/stream_fifo.sh` runs
  without the `timeout` command and then bounds its runs by a watchdog of its
  own; section "Build" lists which scripts use `timeout` (the generated
  `worker-live.sh` requires it).
- **Documentation.** The generators' root checks under Tools; the notes on
  RAT steps and on the `R(4,4)` example.

Version 0.3.1 (tag `v0.3.1`), relative to version 0.3.0:

- **`--root` for every module generator.** `lratcatch-cover-parallel` and
  `lratcatch-stream-gen` accept `--root R`, as `lratcatch-cover-stream` does;
  the default root `LRATCatcher.Generated` is unchanged. A project that
  depends on lrat-catcher needs it (section
  [Use from a downstream project](#use-from-a-downstream-project)).
- **Checks of `--root`.** The three generators refuse a root that is not a
  dotted Lean module name (such as `.A`, `A..B`, `A.` or `1A.B`), a repeated
  `--root`, and a root whose first component is `LRATCatcher` when the
  current directory has a `lakefile.toml` or `lakefile.lean` and is not the
  lrat-catcher checkout. The checks look only at the arguments and the current
  directory, and run before a generator reads its input files or writes or
  deletes anything.
- **Renumbering tool of `worker-live.sh`.** With `--compact`, the generated
  script looks for `lratcatch-compact-renumber` in `.lake/build/bin/` of the
  package root and then in `.lake/packages/LRATCatcher/.lake/build/bin/`, so it
  also finds the tool when lrat-catcher is a dependency. Regenerate the
  scripts.
- **Documentation.** New section "Use from a downstream project"; `--root`,
  `--seg-group` and `--chain-prev` under Tools, and `--seg-group` in the usage
  text of `lratcatch-cover-stream`; the `lrat_reflect_cnf` example writes
  clauses with `.ofLiterals`; the work files of `worker-live.sh` are under
  `TMPDIR`; where `lrat_stream` and `lrat_decide` put temporary files; the
  axioms of the S(4) = 44 example.
- **Tests.** `scripts/downstream_test.sh` (run by `scripts/run_all_tests.sh`)
  uses the checkout from a temporary project that depends on it.

Version 0.3.0 (tag `v0.3.0`), relative to version 0.2.x and the pre-release
tag `v0.3.0-lean4.36`:

- **Lean version.** Lean v4.36.0 (version 0.2.x: v4.30.0); certificates with
  extension variables are accepted (section "Requirements").
- **Module renamed.** The module `LRATCatcher.StreamOracle` is now
  `LRATCatcher.StreamImport` (`LRATCatcher/StreamImport.lean`); there is no
  module under the old name. Generated module sets import it: regenerate them
  (or change their import line).
- **Stream commands fail by ending the process.** A failed check of
  `lrat_stream`, `lrat_stream_cnf` or `lrat_stream_cnf_compact` is not a
  command error: the Lean process exits with code 1 and prints
  `lrat-catcher: stream check failed (<path>): <reason>; terminating (run
  lrat_stream_check for details)` on stderr; no `.olean` is written (section
  "Streaming import").
- **Diagnostic command.** `lrat_stream_check (t) "path"`,
  `lrat_stream_check_compact (t) "path" K` and `lrat_stream_check_file
  "base.cnf" "path" [K]` run the check of the import with the same reader and
  loop as an evaluation, prove nothing and add nothing to the environment, and
  report the result as a message instead of ending the process, for example
  `lrat_stream_check (examples/php43/leaf1.lrat): accepted: 1 block (ASCII,
  4096 lines per block)`, or an error with the reason and the first failing
  action:
  `first failing action: block 0, action 8 (line 9): RUP addition of clause 28: literals [-3], hints [24, 26, 18, 20, 3, 5]`
  (section "Streaming import", *Failure*).
- **Removed declarations.** `certFeed`, `certFeedImpl`, `FeedTy`,
  `withStreamFeed`, `streamReset`, `elabNativeStreamTheorem`, the per-import
  feed constants `<name>_feed`, the environment variable
  `LRATCATCHER_STREAM_PATH`, and the module `LRATCatcher.StreamFeedIrrel` with
  its `*_feed_agree` theorems. A downstream streaming command uses
  `elabStreamImport`.
- **Axiom of streamed theorems.** The native-evaluation axiom of a streamed
  theorem now states `streamAcceptsAt path cnf fuel = true` (compacting:
  `streamAcceptsAtC path cnf fuel k = true`), turned into `cnf.Unsat` by
  `streamAcceptsAt_sound` (`streamAcceptsAtC_sound`).
- **Checks that can reject a command that used to succeed.** Every command
  checks the axioms of its theorem, and the commands whose statement is
  determined by a file or by numbers also check the statement; on failure the
  theorem is not added and the error is one of
  - `<cmd>: the elaborated statement of '<n>' differs from the one the command intended (…); the theorem was not added`
  - `<cmd>: the proof of '<n>' depends on the axiom(s) [...], not allowed[ in kernel mode (no native-evaluation axiom)]…; the theorem was not added`
  - `<cmd>: no theorem '<n>' was added`, `<cmd>: '<n>' was not added as a theorem`

  Kernel mode rejects every axiom with a `_native` name component and
  `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, also as
  axioms of the constants of a user statement.
- **New commands in generated modules.** The generators now write
  `lrat_dimacs_def base "…"` in `Base` (for a DIMACS base) and
  `lrat_assert_unsat base_unsat base` at the end of `Main` (not in derive
  mode); `StreamGen` modules import `LRATCatcher.Reflect`. Regenerate
  existing module sets. Their errors:
  - `lrat_dimacs_def: '<n>' was not defined as LRATCatcher.parseDimacs of the given text (…)`
  - `lrat_dimacs_def: the definition of '<n>' is not an ordinary definition: <reasons> (…)`
  - `lrat_assert_unsat: '<thm>' is not a theorem`, `lrat_assert_unsat: the statement of '<thm>' is … not the Expr …`
  - `lrat_assert_unsat: '<base>' carries [...]: native evaluation of propositions about it does not run its definition`
  - `lrat_assert_unsat: the proof of '<thm>' depends on the axiom(s) [...], not a standard axiom, an axiom of '<base>', or a native-evaluation axiom of a theorem of the modules under '<root>'`

  A final theorem whose proof uses native-evaluation theorems from modules
  outside the generated module set, or a base with a code replacement, now
  fails.
- **`escLean` moved.** The executables no longer define a global `escLean`;
  use `LRATCatcher.escLean` (`LRATCatcher/Basic.lean`). It also escapes CR,
  tab and the other control characters, so embedded text keeps CR LF line ends.
- **Worker exit codes** (`worker-live.sh` of `lratcatch-cover-stream`):
  acceptance is decided by the checker's status, not by the exit code of the
  feed; 2 for a rejected certificate, a module that did not elaborate, or a
  checker ended by a signal other than HUP, INT, KILL, ALRM, TERM, XCPU; 99
  (requeue) for those six, a missing status, infrastructure failures and a
  worker stopped by INT, TERM or HUP. Work files are in a job-private
  directory under `TMPDIR` (default `/tmp`). Regenerate the scripts.
- **Tests.** `scripts/soundness_tests.sh` is a required part of the test set;
  `scripts/run_all_tests.sh` runs everything (section "Build").

## Integrating into a Lake project

Add lrat-catcher as a dependency in your `lakefile.toml`:

```toml
[[require]]
name = "LRATCatcher"
git = "https://github.com/leansolving/lrat-catcher"
rev = "v0.4.0"   # a release tag
```

The equivalent in a Lean `lakefile.lean`:

```lean
require LRATCatcher from git "https://github.com/leansolving/lrat-catcher" @ "v0.4.0"
```

### Use from a downstream project

In a project that requires lrat-catcher as above:

- Put the modules that use the commands in your own package (for example
  under `MyPkg/`) and build them by name. A module named `LRATCatcher.…` is
  looked up in the lrat-catcher package, not in yours.
- Paths in the commands and in the arguments of the executables are relative
  to your package root, where `lake` runs. The example files of lrat-catcher
  are under `.lake/packages/LRATCatcher/`, for example
  `.lake/packages/LRATCatcher/LRATCatcher/Tests/tiny.cnf`.
- Run the executables with `lake exe`, for example
  `lake exe lratcatch-cover-parallel …`.
- Give the module generators (`lratcatch-cover-parallel`,
  `lratcatch-stream-gen`, `lratcatch-cover-stream`) the option
  `--root MyPkg.Generated`: the modules are then named
  `MyPkg.Generated.<Name>.…` and written to `MyPkg/Generated/<Name>/`, and
  `bash MyPkg/Generated/<Name>/build.sh` builds them from your package root.
  For `lratcatch-cover-stream` this holds only after `driver.sh` or
  `worker-live.sh` has built its streaming modules; its `build.sh` stops
  otherwise. Outside the lrat-catcher checkout, in a directory with a
  `lakefile.toml` or `lakefile.lean`, the generators refuse a root under
  `LRATCatcher`, the default `LRATCatcher.Generated` included.
- With `--compact`, the generated `worker-live.sh` needs the renumbering tool
  built in the dependency: `lake build lratcatch-compact-renumber`.

`scripts/downstream_test.sh` runs these steps in a temporary project.

## Showcases

`LRATCatcher/Showcases/` has verified CNF encodings that connect SAT results back
to combinatorial questions, each with an `#print axioms`-checked theorem.
`LRATCatcher/Tests/SchurTest.lean` and `RamseyTest.lean` build them end to end:

- **Schur numbers.** `S(3) = 13`, via `schur_lrat` plus a witness coloring.
- **Ramsey numbers.** `R(3,3) = 6`, via `ramsey_lrat` and a cube-and-conquer
  variant, plus a Paley-graph lower-bound witness.

- **S(4) = 44**, end to end by cube-and-conquer with streamed certificates:
  `examples/schur4cc/` (see the next section).

This repository also ships the lower-bound witness `R(4,4) > 17`. The matching
upper bound is not part of this repository: its cube-and-conquer certificates
(85 GB) are too large to ship.

## Worked example: S(4) = 44 in a few minutes

`bash examples/schur4cc/run.sh` (run in the lrat-catcher checkout: the script
changes to the root of the checkout that contains it, uses the executables in
its `.lake/build/bin` and regenerates the checked-in modules; needs `cadical`
and `python3`) runs the whole cube-and-conquer pipeline on one core: the Lean
encoding `Schur.encodeK 4 45` is printed to DIMACS, split into eight cubes,
each leaf is refuted by CaDiCaL, the eight certificates (about 280 MB) are
checked as they stream from disk, the cover certificate (118 bytes as checked
in) is embedded, and the proved lemma `cover_unsat` composes everything into

```lean
theorem S4 : schurNumber 4 44
```

stated about colorings, with one `native_decide` axiom per leaf, one for the
cover, one for the equality `cubes_eq` of the cube lists, and one for the
lower-bound witness. `examples/schur4cc/README.md` walks through every command and
explains what the theorem states; the generated modules are checked in under
`LRATCatcher/Examples/Schur4CC/`.

## Tools

- `lake exe lratcatch-export base.cnf cubes.icnf outdir` splits a base formula
  and cube file into per-leaf CNFs plus a negated-cubes CNF.
- `lake exe lratcatch-cover-parallel base.cnf cubes.icnf leafPrefix cover.lrat Name [chunkSize] [--part …] [--root R]`
  emits a parallel-buildable module set for a cube-and-conquer run (see
  [Parallel cube-and-conquer](#parallel-cube-and-conquer)).
- `lake exe lratcatch-cover-stream base.cnf cubes.icnf cover.lrat recubed.txt subicnfdir negsubdir streamdir Name [K] [--base-term T --import M] [--root R] [--rel] [--units-last] [--compact KC] [--seg-group G] [--part …]`
  emits a cube-and-conquer module set whose leaf certificates are *streamed*
  (`lrat_stream_cnf`, one axiom per leaf; a stream path is a file or a FIFO:
  the generated `driver.sh` feeds FIFOs from a zstd archive, the generated
  `worker-live.sh` feeds them from a live solver through a scratch file),
  with an optional second cubing level for re-cubed leaves and an optional encoder
  term as the base (see the worked example above). `--seg-group G` (default
  256, at least 2): `Main` joins the cube lists of the chunk and parent
  modules in groups of at most `G` and then joins the groups, which bounds the
  nesting depth of these `++` expressions and of their proofs by `G` for up to
  `G²` modules.
- `lake exe lratcatch-stream-gen (chunk|derive) base.cnf cert.lrat Name chunkLines [--delete-cert] [--chain-prev Module snapDef] [--root R]`
  emits a chunked module set for one large certificate, or checks a
  derivation and externalizes the derived formula (see
  [Streaming import](#streaming-import-large-certificates)).
  `--chain-prev Module snapDef` (derive mode only) states the base as the
  formula derived by an earlier derive run, the term `externSnap` of that
  run's last snapshot, the definition `snapDef` in the module `Module`;
  `base.cnf` must then be the `fprime.cnf` of that run.
- `--root R` (all three module generators above) sets the module-name root of
  the emitted set, default `LRATCatcher.Generated`; the files are written to
  the directory `R` with dots as slashes. The generators check `R` before they
  read their input (a dotted module name; a root under `LRATCatcher` only in
  the lrat-catcher checkout or outside a package directory). A project that
  depends on lrat-catcher passes a root in its own package (see
  [Use from a downstream project](#use-from-a-downstream-project)).
- `lake exe lratcatch-compact-renumber base.cnf in.lrat out.lrat K [--block B]`
  renumbers a certificate, streaming, to the positions the compacting checker
  uses (`lrat_stream_cnf_compact` / `--compact K`); `-` reads stdin or writes
  stdout.
- `lake exe lratcatch-normalize base.cnf in.lrat out.lrat` renumbers a
  gapped-id certificate (e.g. from `drat-trim -L`) to dense ids.
- `scripts/stream_fifo.sh [runs]` exercises the zero-storage FIFO path
  end-to-end against a live solver.
- `lake exe lratcatch-gen schur k n out.cnf` (`k` colors on `{1..n}`) and
  `lake exe lratcatch-gen ramsey n s t out.cnf` (`n` vertices, forbidden cliques
  `K_s`/`K_t`) generate showcase formulas from the same encodings the commands
  certify against.
- `examples/gen_php.py` and `examples/gen_static_cubes.py` generate the
  pigeonhole instances and the 2^k cube splits used by the examples.

## Related projects

- [PBLean](https://github.com/leansolving/pblean): verified pseudo-Boolean proof
  checking in Lean 4, the pseudo-Boolean counterpart to this clausal (CNF/LRAT)
  tool.

## Issues and contributions

Bug reports and questions are welcome on the
[issue tracker](https://github.com/leansolving/lrat-catcher/issues), and
contributions via pull request.

## License

MIT. See [LICENSE](LICENSE).
