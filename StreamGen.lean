import LRATCatcher.Stream
import LRATCatcher.GenRoot

/-!
# `lratcatch-stream-gen` — emit a chunked (resumable) LRAT import as Lean modules

Splits one LRAT certificate into chunks of at most `chunkLines` text lines and
emits one Lean module per chunk, each discharging a single `native_decide`
step check (`stepStart`/`stepMid`/`stepFinish` from `LRATCatcher.Stream`).
Between chunks the checker state crosses module boundaries as a `Snapshot`
(its own module, shared by producer and consumer, so chunk modules stay
mutually independent and Lake builds them in parallel). The certificate file
is consumed **streaming** — at most one chunk of text is in memory — and can
be deleted right after generation (`--delete-cert`): the emitted modules
contain everything the proof needs.

Two modes:

* `chunk` — the certificate is a refutation (ends in the empty clause).
  `Main.lean` composes the steps to `base_unsat : base.Unsat` with one
  `native_decide` axiom per chunk and nothing else.
* `derive` — the certificate is a *derivation* `F ⊢ F′` (no empty clause;
  e.g. a presolve trace). `F ⊢ F′` means refutation transfer: a refutation of
  `F′` gives one of `F`; with RAT steps, `F` need not entail `F′`. Emits `fprime.cnf` (the derived formula, original
  variable names) for cubing/solving, and `Main.lean` provides
  `deriv_transfer : (externSnap snapM).Unsat → base.Unsat`; refute
  `externSnap snapM` with the cube-and-conquer machinery (`checkCover` /
  `lratcatch-cover-parallel`) and compose.

Usage:
  lratcatch-stream-gen (chunk|derive) base.cnf cert.lrat Name chunkLines
      [--delete-cert] [--chain-prev <FullModuleName> <snapDefName>] [--root R]

`--root R`: module-name root of the emitted set (default `LRATCatcher.Generated`;
the directory is `R` with `.` → `/`). A project that depends on lrat-catcher passes
a root under its own package, e.g. `--root MyPkg.Generated`: Lake looks for every
module named `LRATCatcher.*` in the lrat-catcher package.

`--pad <v>` is refused with an error. Padding a base with a tautology on a
fresh variable was needed for the variable bound of the LRAT checker of earlier
Lean versions; the checker of this toolchain has no variable bound. Its padding
clause would also take a position (clause ids are push positions), so a
certificate numbered for a padded base (additions numbered from #base+1, the
padding clause without an id) is imported without `--pad`.

`--chain-prev <Mod> <snap>` (derive mode): `base := externSnap Mod.snap`
(a Lean *term*, no file string; `Mod` imported). The tool still reads
`base.cnf` for its streaming pre-check, so the caller must pass the previous
batch's emitted `fprime.cnf`; the generated `native_decide` re-check is the
authority, so a term/file mismatch cannot establish a false refutation: it may
fail the check at build time, or it may describe another valid deduction.

Emits under `<R as a path>/<Name>/` (default `LRATCatcher/Generated/<Name>/`):
  Base.lean     — `base : CNF Nat` (the DIMACS string + parser)
  Snap<j>.lean  — boundary snapshot `snap<j>` (compact text codec)
  Chunk<j>.lean — one `native_decide` step check
  Main.lean     — pure composition, no `native_decide`
  build.sh      — retry wrapper (transient per-module failures)
  fprime.cnf    — derive mode only: DIMACS of the derived formula

The generator *runs* the resumable checker while splitting, so an invalid
certificate fails here, not at build time; snapshots are additionally
round-tripped through their codec before being written.
-/

open Std.Sat Std.Tactic.BVDecide.LRAT LRATCatcher
open Std.Tactic.BVDecide.LRAT.Internal

def die {α} (msg : String) : IO α := do
  IO.eprintln s!"lratcatch-stream-gen: {msg}"
  IO.Process.exit 1

def readInput (path : String) : IO String := do
  try IO.FS.readFile path
  catch e => die s!"cannot read '{path}': {e}"

def writeOut (path content : String) : IO Unit := do
  try IO.FS.writeFile path content
  catch e => die s!"cannot write '{path}': {e}"

/-- Read up to `k` complete lines; `""` only at end of file. -/
def readBlock (h : IO.FS.Handle) (k : Nat) : IO String := do
  let mut buf : String := ""
  for _ in [0:k] do
    let line ← h.getLine
    if line.isEmpty then
      break
    buf := buf ++ line
  return buf

/-- The namespace a module lives in: the fully-qualified module name with its
    last `.`-component dropped (e.g. `LRATCatcher.Generated.Batch0.Snap5` ↦
    `LRATCatcher.Generated.Batch0`). Used by `--chain-prev` to qualify the
    previous batch's snapshot def, which lives in the module's namespace. -/
def dropLastComponent (m : String) : String :=
  String.intercalate "." (m.splitOn ".").dropLast

/-- The error for `--pad`: padding is not needed on this toolchain, and a
    padding clause would shift the position of every added clause. -/
def padRefused : String :=
  "--pad is not supported: the LRAT checker of this toolchain has no variable bound, " ++
  "so a padding tautology is not needed. A padding clause would also take a clause " ++
  "position and shift every added clause by one, so a certificate numbered for a " ++
  "padded base (additions numbered from #base+1, the padding clause without an id) " ++
  "must be imported without --pad."

/-- Parse the optional trailing flags after the five positional arguments:
    `--delete-cert`, `--chain-prev <FullModuleName> <snapDefName>`, `--root R`
    (in any order); `--pad` is refused (`padRefused`). Returns
    `(deleteCert, chainPrev?, root?)`. -/
partial def parseFlags :
    List String → Bool → Option (String × String) → Option String →
    IO (Bool × Option (String × String) × Option String)
  | [], d, c, r => pure (d, c, r)
  | "--delete-cert" :: rest, _, c, r => parseFlags rest true c r
  | "--pad" :: _, _, _, _ => die padRefused
  | "--chain-prev" :: m :: s :: rest, d, _, r =>
      if m.isEmpty || s.isEmpty || (m.splitOn ".").dropLast.isEmpty then
        die s!"--chain-prev expects <FullModuleName> <snapDefName>, and FullModuleName must be dotted (got '{m}' '{s}')"
      else parseFlags rest d (some (m, s)) r
  | "--root" :: _ :: _, _, _, some _ => die "--root is given more than once"
  | "--root" :: r :: rest, d, c, none => parseFlags rest d c (some r)
  | other, _, _, _ => die s!"unrecognized trailing arguments: {other}"

def main (args : List String) : IO UInt32 := do
  let usage := "usage: lratcatch-stream-gen (chunk|derive) base.cnf cert.lrat Name chunkLines [--delete-cert] [--chain-prev <FullModuleName> <snapDefName>] [--root R]\n  --root R: module-name root of the emitted set (default LRATCatcher.Generated; directory R with dots as slashes)"
  let (mode, baseFile, certFile, name, chunkArg, rest) ←
    match args with
    | m :: b :: c :: n :: k :: r => pure (m, b, c, n, k, r)
    | _ => die usage
  let deriveMode ←
    match mode with
    | "chunk" => pure false
    | "derive" => pure true
    | _ => die usage
  let (deleteCert, chainPrev, rootArg) ← parseFlags rest false none none
  -- `--root R`: module-name root of the emitted set (default
  -- `LRATCatcher.Generated`); the directory is `R` with `.` → `/`.
  let root := rootArg.getD "LRATCatcher.Generated"
  -- checked before any input file is read or anything is written or deleted (`genRootError?`)
  if let some e ← genRootError? root then die e
  if chainPrev.isSome && !deriveMode then
    die "--chain-prev is derive-mode only (it replaces the base term of a chained derivation)"
  let some chunkLines := chunkArg.toNat? | die "chunkLines must be a number"
  if chunkLines == 0 then die "chunkLines must be ≥ 1"
  if name.isEmpty || name.front.isDigit
      || !name.all (fun c => c.isAlpha || c.isDigit || c == '_') then
    die s!"Name '{name}' must be a Lean identifier component (letters, digits, '_'; not digit-initial)"

  let baseStr ← readInput baseFile
  -- the DIMACS text is embedded in Base.lean: refuse input where the parser's
  -- leniency could matter, as the elaboration commands do
  match checkDimacsText baseFile baseStr with
  | .error msg => die msg
  | .ok warnings => for w in warnings do IO.eprintln s!"lratcatch-stream-gen: warning: {w}"
  -- The formula the certificate is checked against.
  let cnf := parseDimacs baseStr
  let modPrefix := s!"{root}.{name}"
  let dir := s!"{root.replace "." "/"}/{name}"
  try IO.FS.createDirAll dir
  catch e => die s!"cannot create directory '{dir}': {e}"

  -- The base term as it is emitted in Base.lean.  Without `--chain-prev` it is
  -- the DIMACS file embedded as a string + parser; with `--chain-prev M s` it
  -- is `externSnap M.s` (M imported, s its snapshot def, in M's namespace) — no
  -- file string embedded.
  let baseImport := match chainPrev with
    | some (m, _) => s!"import {m}\n"
    | none => "import LRATCatcher.Reflect\n"
  -- the file-based base is defined by `lrat_dimacs_def`, which checks that the
  -- definition is `parseDimacs` of the embedded text (a string-literal handler
  -- of an imported module cannot change it)
  let baseDef := match chainPrev with
    | some (m, s) => s!"def base : CNF Nat := LRATCatcher.externSnap {dropLastComponent m}.{s}\n"
    | none => s!"lrat_dimacs_def base \"{escLean baseStr}\"\n"
  -- `--chain-prev`: the base term is the previous batch's derived formula, which
  -- lives only as a Lean term.  The tool re-reads it from `base.cnf` for its
  -- streaming pre-check, so the caller MUST pass the previous batch's emitted
  -- `fprime.cnf` (which equals `externSnap` of that snapshot) as `base.cnf`.
  -- The tool cannot verify the term↔file correspondence across processes; the
  -- authority is the generated modules' `native_decide` re-check, so a mismatch
  -- cannot establish a false refutation: it may fail the check at build time,
  -- or it may describe another valid deduction.
  let chainNote := match chainPrev with
    | some _ =>
      s!"-- base term = previous batch's derived formula (externSnap of its snapshot);\n" ++
      s!"-- re-checked by native_decide in the Chunk modules, so a term/file mismatch\n" ++
      s!"-- cannot establish a false refutation: it may fail the check at build time,\n" ++
      s!"-- or it may describe another valid deduction.\n"
    | none => ""

  -- ---- Base.lean ----
  writeOut s!"{dir}/Base.lean" <| String.join
    [s!"import LRATCatcher.Stream\n{baseImport}\nopen Std.Sat LRATCatcher\n\nnamespace {modPrefix}\n\n",
     chainNote,
     s!"{baseDef}\nend {modPrefix}\n"]

  -- ---- stream the certificate, one chunk at a time ----
  let certH ← try IO.FS.Handle.mk certFile .read
    catch e => die s!"cannot read '{certFile}': {e}"
  let mut f : State := .ofCNF cnf
  let mut j : Nat := 0          -- chunks emitted
  let mut refuted := false
  repeat
    let text ← readBlock certH chunkLines
    if text.isEmpty then
      break
    let acts := parseActions text
    if acts.isEmpty then
      die s!"chunk {j+1}: no parsable LRAT actions (parse error in '{certFile}'?)"
    j := j + 1
    match runChunk f acts 0 with
    | none => die s!"chunk {j} fails the LRAT check"
    | some .refuted =>
      if deriveMode then
        die s!"chunk {j}: the certificate derives the empty clause — a refutation, not a derivation (use chunk mode)"
      if j == 1 then
        die "certificate refutes within the first chunk — no chunking needed (use lrat_reflect, or a smaller chunkLines)"
      writeOut s!"{dir}/Chunk{j}.lean" <| String.join
        [s!"import {modPrefix}.Base\nimport {modPrefix}.Snap{j-1}\n\n",
         s!"namespace {modPrefix}\n\nset_option maxHeartbeats 0 in\n",
         s!"theorem step{j} : LRATCatcher.stepFinish snap{j-1}\n",
         s!"    (LRATCatcher.parseActions \"{escLean text}\") = true := by native_decide\n\n",
         s!"end {modPrefix}\n"]
      refuted := true
      let trailing ← readBlock certH 1
      unless trailing.isEmpty do
        IO.eprintln s!"lratcatch-stream-gen: warning: certificate lines after the refutation in chunk {j} are ignored"
      break
    | some (.more f') =>
      let snap := serialize f'
      let snapStr := printSnap snap
      unless parseSnap snapStr == snap do
        die s!"internal error: snapshot {j} fails its codec round-trip"
      writeOut s!"{dir}/Snap{j}.lean" <| String.join
        [s!"import LRATCatcher.Stream\n\nnamespace {modPrefix}\n\n",
         s!"def snap{j} : LRATCatcher.Snapshot := LRATCatcher.parseSnap \"{escLean snapStr}\"\n\n",
         s!"end {modPrefix}\n"]
      let step :=
        if j == 1 then
          s!"theorem step1 : LRATCatcher.stepStart base\n" ++
          s!"    (LRATCatcher.parseActions \"{escLean text}\") snap1 = true := by native_decide\n"
        else
          s!"theorem step{j} : LRATCatcher.stepMid snap{j-1}\n" ++
          s!"    (LRATCatcher.parseActions \"{escLean text}\") snap{j} = true := by native_decide\n"
      let imports :=
        if j == 1 then s!"import {modPrefix}.Base\nimport {modPrefix}.Snap1\n"
        else s!"import {modPrefix}.Base\nimport {modPrefix}.Snap{j-1}\nimport {modPrefix}.Snap{j}\n"
      writeOut s!"{dir}/Chunk{j}.lean" <| String.join
        [imports, s!"\nnamespace {modPrefix}\n\nset_option maxHeartbeats 0 in\n",
         step, s!"\nend {modPrefix}\n"]
      f := f'

  let m := j
  if m == 0 then die s!"'{certFile}' is empty"
  if !deriveMode && !refuted then
    die "certificate ends without deriving the empty clause — a derivation, not a refutation (use derive mode)"

  -- ---- derive mode: the derived formula, for cubing and solving ----
  if deriveMode then
    let fp := externSnap (serialize f)
    unless dimacsRoundTrip fp do
      die "internal error: fprime.cnf fails the DIMACS round-trip self-check"
    writeOut s!"{dir}/fprime.cnf" fp.dimacs

  -- ---- Main.lean : pure composition, no native_decide ----
  let mut inner : String := ""
  if deriveMode then
    if m == 1 then
      inner := "LRATCatcher.stepStart_extern step1 hx"
    else
      inner := s!"(LRATCatcher.stepMid_extern step{m} hx)"
      for k in [2:m] do
        let i := m + 1 - k   -- m-1 down to 2
        inner := s!"(LRATCatcher.stepMid_sound step{i} {inner})"
      inner := s!"LRATCatcher.stepStart_sound step1 {inner}"
  else
    inner := s!"(LRATCatcher.stepFinish_sound step{m})"
    for k in [2:m] do
      let i := m + 1 - k
      inner := s!"(LRATCatcher.stepMid_sound step{i} {inner})"
    inner := s!"LRATCatcher.stepStart_sound step1 {inner}"
  let mut mainParts : Array String := #[]
  for i in [1:m+1] do
    mainParts := mainParts.push s!"import {modPrefix}.Chunk{i}\n"
  if deriveMode && m ≥ 1 then
    mainParts := mainParts.push s!"import {modPrefix}.Snap{m}\n"
  mainParts := mainParts.push "import LRATCatcher.Reflect\n"
  mainParts := mainParts.push s!"\nopen Std.Sat LRATCatcher\n\nnamespace {modPrefix}\n\n"
  mainParts := mainParts.push "set_option maxRecDepth 1000000 in\n"
  if deriveMode then
    mainParts := mainParts.push <| String.join
      [s!"/-- Certified derivation: any refutation of the derived formula\n",
       s!"    `externSnap snap{m}` (see `fprime.cnf`) refutes `base`. -/\n",
       s!"theorem deriv_transfer (hx : (LRATCatcher.externSnap snap{m}).Unsat) : base.Unsat :=\n",
       s!"  {inner}\n\n#print axioms deriv_transfer\n\n"]
    mainParts := mainParts.push s!"end {modPrefix}\n"
  else
    mainParts := mainParts.push <| String.join
      [s!"theorem base_unsat : base.Unsat :=\n  {inner}\n\n",
       s!"#print axioms base_unsat\n\n",
       -- checks the statement and the axioms of the final theorem
       s!"lrat_assert_unsat base_unsat base\n\nend {modPrefix}\n"]
  writeOut s!"{dir}/Main.lean" (String.join mainParts.toList)

  -- ---- build.sh : retry wrapper (Lake is incremental; retries rebuild only
  -- failed modules — recovers transient single-module failures) ----
  let buildLines : List String :=
    ["#!/bin/bash",
     s!"# Build {modPrefix}.Main, retrying transient per-module build failures.",
     "# Run from the package root.",
     "set -u",
     "# wide generated compositions can overflow the OS thread stack during",
     "# elaboration (exit 134); an unlimited stack is the first remedy",
     "ulimit -s unlimited 2>/dev/null || true",
     s!"TARGET=\"{modPrefix}.Main\"",
     "ATTEMPTS=\"${1:-}\"; [ -z \"$ATTEMPTS\" ] && ATTEMPTS=3",
     "i=1",
     "while [ \"$i\" -le \"$ATTEMPTS\" ]; do",
     "  if lake build \"$TARGET:olean\"; then echo \"build.sh: $TARGET OK (attempt $i)\"; exit 0; fi",
     "  echo \"build.sh: attempt $i failed; retrying (rebuilds only failed modules)\" 1>&2",
     "  i=$((i+1))",
     "done",
     "echo \"build.sh: FAILED after $ATTEMPTS attempts\" 1>&2; exit 1"]
  writeOut s!"{dir}/build.sh" (String.intercalate "\n" buildLines ++ "\n")

  if deleteCert then
    try IO.FS.removeFile certFile
    catch e => die s!"cannot delete '{certFile}': {e}"

  let kind := if deriveMode then "derivation" else "refutation"
  IO.println s!"lratcatch-stream-gen: {kind}, {m} chunk(s) (≤ {chunkLines} lines each) in {dir}/"
  if deriveMode then
    IO.println s!"  derived formula: {dir}/fprime.cnf  (cube + refute it, then compose with deriv_transfer)"
  if deleteCert then
    IO.println s!"  certificate '{certFile}' deleted (modules are self-contained)"
  IO.println s!"  build (retries transient failures): bash {dir}/build.sh"
  IO.println s!"  or directly (no retry):             lake build {modPrefix}.Main:olean"
  return 0
