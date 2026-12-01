import LRATCatcher.StreamImport

/-!
  StreamAcceptsTest — the one-sided acceptance layer (`streamAcceptsAt`,
  `streamAcceptsAtC`, `elabStreamImport`, `streamCheck`).

  1. Imports of PHP(4,3) leaves and of the PHP(4,3) base formula (binary
     certificate, examples/php43/base.bin.lrat, written by CaDiCaL 2.1.2 with
     `--lrat`) through `elabStreamImport` and directly through
     `streamAcceptsAt_sound`/`streamAcceptsAtC_sound`, plain and compacting.
     examples/php43/leaf1.k1b4.lrat is leaf1.lrat renumbered for compaction
     after every block of 4 lines
     (`lratcatch-compact-renumber leaf1.cnf leaf1.lrat leaf1.k1b4.lrat 1 --block 4`),
     examples/php43/leaf1.k2b4.lrat the same for compaction after every
     second block (`... leaf1.k2b4.lrat 2 --block 4`).
     examples/php43/leaf1.k1pad.lrat is leaf1.lrat with 4095 empty deletion
     lines (`23 d 0`) after its first line (which deletes clause 2), 4111
     lines, renumbered for compaction after every block of the default size
     (`... leaf1.k1pad.lrat 1 --block 4096`): with the default block size its
     first block ends with clause 2 deleted, so the compaction after it
     shifts the clause positions, and the rest refers to the shifted ones.
  2. A differential test: the verdict of `streamCheck` (the IO action the
     implementations of `streamAcceptsAt`/`streamAcceptsAtC` run) on a file
     equals the pure
     check `checkStreamCnf`/`checkStreamCnfC` applied to the feed
     `fun i => blocks[i]?`, where `blocks` are the same file's blocks read
     once with `streamReadBlocks`. Cases: accepting certificates, an empty
     file, truncated certificates, a wrong formula, too little fuel, several
     block sizes, a compaction interval other than the one renumbered for.

  Paths are relative to the package root (`lake build
  LRATCatcher.Tests.StreamAcceptsTest`, or `lake env lean` from the root).
  Build this module with `LRATCATCHER_STREAM_BLOCK` UNSET: the theorems of
  part 1 that go through the implementation (`native_decide`) read the block
  size from it (the differential test passes the block size explicitly).
-/

namespace LRATCatcher.Tests.StreamAcceptsTest

open LRATCatcher Std.Sat Std.Tactic.BVDecide.LRAT

set_option Elab.async false

/-- examples/php43/leaf1.cnf: the base formula plus the unit cube `1`. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

/-- examples/php43/leaf2.cnf: the base formula plus the unit cube `-1`. -/
def c2 : String := "p cnf 12 23\n-1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

/-- examples/php43/base.cnf. -/
def base : String := include_str "../../examples/php43/base.cnf"

open Lean Elab Command in
/-- `stream_import n (t) "path" [k]`: `elabStreamImport` as a command. -/
elab "stream_import " n:ident ppSpace t:term:max ppSpace p:str k:(ppSpace num)? : command =>
  elabStreamImport n t p.getString (k.map (·.getNat))

/-! ## 1. Imports -/

-- through `elabStreamImport`, plain
stream_import leaf1 (LRATCatcher.parseDimacs c1) "examples/php43/leaf1.lrat"
stream_import leaf2 (LRATCatcher.parseDimacs c2) "examples/php43/leaf2.lrat"
-- through `elabStreamImport`, compacting (k = 1; the certificate is one block
-- of the default size, so it refutes before the first compaction)
stream_import leaf1_c (LRATCatcher.parseDimacs c1) "examples/php43/leaf1.lrat" 1
-- binary certificate
stream_import base_bin (LRATCatcher.parseDimacs base) "examples/php43/base.bin.lrat"

-- directly, plain
theorem leaf1_d_ok :
    streamAcceptsAt "examples/php43/leaf1.lrat" (parseDimacs c1) streamFuel = true := by
  native_decide
theorem leaf1_d : (parseDimacs c1).Unsat := streamAcceptsAt_sound _ _ _ leaf1_d_ok

-- directly, compacting with k = 1: with the default block size leaf1.lrat
-- is one block and refutes before the first compaction (no compaction
-- happens; renumbered certificates with 4-line blocks are in the
-- differential test below and in the soundness case N10)
theorem leaf1_dc_ok :
    streamAcceptsAtC "examples/php43/leaf1.lrat" (parseDimacs c1) streamFuel 1 = true := by
  native_decide
theorem leaf1_dc : (parseDimacs c1).Unsat := streamAcceptsAtC_sound _ _ _ _ leaf1_dc_ok

-- directly, with a real compaction through the implementation: the padded
-- certificate is two blocks of the default size, compacted after the first
-- (the differential test shows that it is rejected without compaction)
theorem leaf1_pad_ok :
    streamAcceptsAtC "examples/php43/leaf1.k1pad.lrat" (parseDimacs c1) streamFuel 1 = true := by
  native_decide
theorem leaf1_pad : (parseDimacs c1).Unsat := streamAcceptsAtC_sound _ _ _ _ leaf1_pad_ok

theorem both : (parseDimacs c1).Unsat ∧ (parseDimacs c2).Unsat := ⟨leaf1, leaf2⟩

#print axioms both
#print axioms leaf1_c
#print axioms base_bin
#print axioms leaf1_d
#print axioms leaf1_dc
#print axioms leaf1_pad
#check @leaf1._native.native_decide.ax_1
#check @leaf1_c._native.native_decide.ax_1
-- the pure run of the loop is the pure check (kernel-checked)
#print axioms streamLoopM_checkStreamCnf
#print axioms streamLoopM_checkStreamCnfC
-- an accepting value of the IO term yields a feed accepted by the pure check
-- (every reader and world; kernel-checked)
#print axioms streamLoopM_id_congr
#print axioms streamLoopM_est
#print axioms streamLoopM_io_checkStreamCnf
#print axioms streamLoopM_io_checkStreamCnfC
#print axioms streamCheck_checkStreamCnf
#print axioms streamCheck_checkStreamCnfC

/-! ## 2. Differential test: `streamCheck` against the pure checks -/

/-- Verdict of `streamCheck`. -/
def verdictRun (cnf : CNF Nat) (path : String) (fuel : Nat) (k bl : Option Nat) : IO Bool := do
  match ← streamCheck cnf path fuel k bl with
  | .ok () => return true
  | .error _ => return false

/-- Verdict of the pure check on the feed built from the same file's blocks. -/
def verdictPure (cnf : CNF Nat) (path : String) (fuel : Nat) (k bl : Option Nat) : IO Bool := do
  let blocks ← streamReadBlocks path bl
  let feed : Nat → Option (Array IntAction) := fun i => blocks[i]?
  return match k with
    | none => checkStreamCnf cnf feed fuel
    | some k => checkStreamCnfC cnf feed fuel k

/-- Both verdicts must agree and equal `expected` (when given). -/
def agree (name : String) (cnf : CNF Nat) (path : String) (fuel : Nat) (k bl : Option Nat)
    (expected : Option Bool) : IO Unit := do
  let r ← verdictRun cnf path fuel k bl
  let p ← verdictPure cnf path fuel k bl
  let n := (← streamReadBlocks path bl).size
  unless r == p do
    throw (IO.userError s!"{name}: streamCheck {r}, pure check {p}")
  if let some e := expected then
    unless r == e do
      throw (IO.userError s!"{name}: verdict {r}, expected {e}")
  IO.println s!"{name}: {n} blocks, verdict {r}"

#eval show IO Unit from do
  let f1 := parseDimacs c1
  let f2 := parseDimacs c2
  let fb := parseDimacs base
  let leaf := "examples/php43/leaf1.lrat"
  let leafC := "examples/php43/leaf1.k1b4.lrat"
  let leafC2 := "examples/php43/leaf1.k2b4.lrat"
  let leafPad := "examples/php43/leaf1.k1pad.lrat"
  let bin := "examples/php43/base.bin.lrat"
  let dir ← IO.FS.createTempDir
  try
    let empty := (dir / "empty.lrat").toString
    IO.FS.writeBinFile empty ByteArray.empty
    -- leaf1.lrat cut in the middle of its 12th line
    let leafText ← IO.FS.readFile leaf
    let lines := leafText.splitOn "\n"
    let cutMid := (dir / "cutmid.lrat").toString
    IO.FS.writeFile cutMid
      ("\n".intercalate (lines.take 11) ++ "\n" ++ (lines[11]!.take 4).toString)
    -- leaf1.lrat without its last line (the empty clause)
    let cutLine := (dir / "cutline.lrat").toString
    IO.FS.writeFile cutLine ("\n".intercalate (lines.take 15) ++ "\n")
    -- the binary certificate cut in the middle, and with garbage appended
    let binBytes ← IO.FS.readBinFile bin
    let binCut := (dir / "bincut.lrat").toString
    IO.FS.writeBinFile binCut (binBytes.extract 0 (binBytes.size / 2))
    let binGarbage := (dir / "bingarbage.lrat").toString
    IO.FS.writeBinFile binGarbage ((binBytes.extract 0 (binBytes.size / 2)) ++ "zz\n".toUTF8)
    -- not LRAT and not UTF-8: first byte 0xff, and a later line with 0xff
    let nonUtf := (dir / "nonutf8.lrat").toString
    IO.FS.writeBinFile nonUtf (⟨#[0xff, 0xfe, 0x31, 0x20, 0x30, 0x0a]⟩ : ByteArray)
    let nonUtfLate := (dir / "nonutf8late.lrat").toString
    IO.FS.writeBinFile nonUtfLate
      ((lines.take 3 |> "\n".intercalate).toUTF8 ++ ⟨#[0x0a, 0x32, 0xff, 0x30, 0x0a]⟩)
    -- accepting certificates, several block sizes
    for bl in [none, some 1, some 2, some 3, some 5, some 16] do
      agree s!"leaf1 plain bl={bl}" f1 leaf streamFuel none bl (some true)
      agree s!"leaf1 compact k=1 bl={bl}" f1 leaf streamFuel (some 1) bl none
      agree s!"base binary bl={bl}" fb bin streamFuel none bl (some true)
    agree "leaf1.k1b4 compact k=1 bl=4" f1 leafC streamFuel (some 1) (some 4) (some true)
    for (k, bl) in [(1, 3), (1, 5), (2, 4), (0, 4)] do
      agree s!"leaf1.k1b4 compact k={k} bl={bl}" f1 leafC streamFuel (some k) (some bl) none
    agree "leaf1.k1b4 plain bl=4" f1 leafC streamFuel none (some 4) none
    -- renumbered for compaction every 2 blocks of 4 lines: the compaction
    -- index matters (k = 1 and k = 3 compact after other blocks)
    agree "leaf1.k2b4 compact k=2 bl=4" f1 leafC2 streamFuel (some 2) (some 4) (some true)
    agree "leaf1.k2b4 compact k=1 bl=4" f1 leafC2 streamFuel (some 1) (some 4) (some false)
    agree "leaf1.k2b4 compact k=3 bl=4" f1 leafC2 streamFuel (some 3) (some 4) (some false)
    -- renumbered for compaction after every block of 4096 lines: accepted
    -- only with that compaction
    agree "leaf1.k1pad compact k=1 bl=4096" f1 leafPad streamFuel (some 1) (some 4096) (some true)
    agree "leaf1.k1pad plain bl=4096" f1 leafPad streamFuel none (some 4096) (some false)
    agree "leaf1.k1pad compact k=2 bl=4096" f1 leafPad streamFuel (some 2) (some 4096) (some false)
    -- rejecting cases
    for bl in [none, some 1, some 4] do
      agree s!"empty bl={bl}" f1 empty streamFuel none bl (some false)
      agree s!"empty compact bl={bl}" f1 empty streamFuel (some 1) bl (some false)
      agree s!"cut mid-line bl={bl}" f1 cutMid streamFuel none bl (some false)
      agree s!"cut at line end bl={bl}" f1 cutLine streamFuel none bl (some false)
      agree s!"cut compact bl={bl}" f1 cutLine streamFuel (some 1) bl (some false)
      agree s!"binary cut bl={bl}" fb binCut streamFuel none bl (some false)
      agree s!"binary garbage bl={bl}" fb binGarbage streamFuel none bl (some false)
      agree s!"non-UTF-8 first byte bl={bl}" f1 nonUtf streamFuel none bl (some false)
      agree s!"non-UTF-8 in line 4 bl={bl}" f1 nonUtfLate streamFuel none bl (some false)
      agree s!"leaf1 cert, leaf2 formula bl={bl}" f2 leaf streamFuel none bl (some false)
    -- fuel: 16 lines in blocks of 4 need 4 blocks
    agree "leaf1 fuel 3 bl=4" f1 leaf 3 none (some 4) (some false)
    agree "leaf1 fuel 4 bl=4" f1 leaf 4 none (some 4) (some true)
    agree "leaf1.k1b4 fuel 3" f1 leafC 3 (some 1) (some 4) (some false)
    agree "leaf1 fuel 0" f1 leaf 0 none none (some false)
  finally
    IO.FS.removeDirAll dir

-- a missing file: `streamCheck` returns an error
#eval show IO Unit from do
  let r ← verdictRun (parseDimacs c1) "examples/php43/no-such-file.lrat" streamFuel none none
  unless r == false do throw (IO.userError "missing file accepted")

end LRATCatcher.Tests.StreamAcceptsTest
