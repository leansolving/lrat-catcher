import LRATCatcher.StreamImport

/-!
  StreamCheckCmdTest — the diagnostic commands `lrat_stream_check`,
  `lrat_stream_check_compact` and `lrat_stream_check_file`.

  1. Fixtures, written to `.lake/stream-check-test/` from
     examples/php43/leaf1.lrat (the edits are asserted): `leaf1.hint9.lrat`
     (the last hint of line 9 removed), `leaf1.bad5.lrat` (line 5 does not
     parse), `leaf1.pad.lrat` (4095 empty deletions `23 d 0` after line 1,
     NOT renumbered: with compaction after every block of 4096 lines the
     ids after line 4096 are wrong; `examples/php43/leaf1.k1pad.lrat` is the
     same certificate renumbered).
  2. Accepted streams (plain, compacting with a renumbered certificate,
     binary, file form) with their block counts.
  3. One case per failure class, with the exact message: missing file,
     empty file, truncated certificate, certificate of another formula,
     a hint removed in the middle, a line that does not parse, binary
     garbage, compacting with a certificate that is not renumbered, a
     stream that is not a regular file.
  4. The command adds no constant (success and failure): the constants of
     the environment (number of imported ones, names of the local ones) are
     the same before and after.
  5. The verdict of `streamCheckCount` (the commands) equals the verdict of
     `streamCheck` (the import) on every stream of this file.

  6. The cost of the diagnosis: on a certificate of 25 blocks whose last
     block is rejected, the check and the diagnosis take at most 10 times
     the accepted check plus one second (a replay that copies the clause
     database per action took about 200 times as long).

  The module ends normally (the commands do not end the process). Build it
  with `LRATCATCHER_STREAM_BLOCK` unset (the default block size of 4096
  lines is part of the expected messages).
-/

namespace LRATCatcher.Tests.StreamCheckCmdTest

open LRATCatcher Std.Sat Lean Elab Command

set_option Elab.async false

/-- examples/php43/leaf1.cnf. -/
def c1 : String := include_str "../../examples/php43/leaf1.cnf"
/-- examples/php43/leaf2.cnf (another formula with the same clause count). -/
def c2 : String := include_str "../../examples/php43/leaf2.cnf"
/-- examples/php43/base.cnf. -/
def base : String := include_str "../../examples/php43/base.cnf"

/-! ## 1. Fixtures -/

#eval show IO Unit from do
  let dir := ".lake/stream-check-test"
  IO.FS.createDirAll dir
  let ls ← IO.FS.lines "examples/php43/leaf1.lrat"
  let write (name : String) (lines : Array String) : IO Unit :=
    IO.FS.writeFile s!"{dir}/{name}" (String.join (lines.toList.map (· ++ "\n")))
  -- line 9 without its last hint
  unless ls[8]! == "28 -3 0 24 26 18 20 3 5 16 0" do throw (IO.userError "line 9 changed")
  let hint9 := ls.set! 8 "28 -3 0 24 26 18 20 3 5 0"
  write "leaf1.hint9.lrat" hint9
  -- line 5 does not parse
  unless ls[4]! == "25 d 7 0" do throw (IO.userError "line 5 changed")
  write "leaf1.bad5.lrat" (ls.set! 4 "25 x 7 0")
  -- 4095 empty deletions after line 1, not renumbered
  write "leaf1.pad.lrat" (#[ls[0]!] ++ Array.replicate 4095 "23 d 0" ++ ls.extract 1 ls.size)
  -- the edits: hint9 and bad5 differ from leaf1.lrat at exactly one line
  let diff (a b : Array String) : List Nat :=
    (List.range a.size).filter fun i => a[i]! != b[i]!
  let h ← IO.FS.lines s!"{dir}/leaf1.hint9.lrat"
  let b ← IO.FS.lines s!"{dir}/leaf1.bad5.lrat"
  unless h.size == ls.size && diff h ls == [8] do throw (IO.userError "hint9: wrong edit")
  unless b.size == ls.size && diff b ls == [4] do throw (IO.userError "bad5: wrong edit")

/-! ## 4. (helper) The command adds no constant -/

/-- Number of imported constants and names of the local constants. -/
def constSnapshot : CommandElabM (Nat × List Name) := do
  let env ← getEnv
  return (env.constants.map₁.size, env.constants.map₂.toList.map (·.1))

/-- `#adds_no_constant cmd`: elaborate `cmd`, then fail unless the
    constants are the same as before. -/
elab "#adds_no_constant " c:command : command => do
  let before ← constSnapshot
  elabCommand c
  let after ← constSnapshot
  unless before == after do
    throwError "the command changed the constants: imported count {if before.1 == after.1 then "unchanged" else "changed"}, \
      new local constants {after.2.filter (!before.2.contains ·)}"
  logInfo m!"constants unchanged"

-- positive control: a definition changes the constants
/--
error: the command changed the constants: imported count unchanged, new local constants [LRATCatcher.Tests.StreamCheckCmdTest.ctlDef]
-/
#guard_msgs (error, drop info) in
#adds_no_constant def ctlDef : Nat := 0

/-! ## 2. Accepted streams -/

/--
info: lrat_stream_check (examples/php43/leaf1.lrat): accepted: 1 block (ASCII, 4096 lines per block)
---
info: constants unchanged
-/
#guard_msgs in
#adds_no_constant lrat_stream_check (parseDimacs c1) "examples/php43/leaf1.lrat"

/--
info: lrat_stream_check_compact (examples/php43/leaf1.k1pad.lrat): accepted: 2 blocks (ASCII, 4096 lines per block, compaction every 1 block)
-/
#guard_msgs in
lrat_stream_check_compact (parseDimacs c1) "examples/php43/leaf1.k1pad.lrat" 1

/--
info: lrat_stream_check (examples/php43/base.bin.lrat): accepted: 1 block (binary, 4096 actions per block)
-/
#guard_msgs in
lrat_stream_check (parseDimacs base) "examples/php43/base.bin.lrat"

/--
info: lrat_stream_check_file (examples/php43/leaf1.lrat): accepted: 1 block (ASCII, 4096 lines per block)
-/
#guard_msgs in
lrat_stream_check_file "examples/php43/leaf1.cnf" "examples/php43/leaf1.lrat"

/-! ## 3. Failure classes -/

-- missing file
/--
error: lrat_stream_check: stream check failed (LRATCatcher/Tests/Negative/no-such-file.lrat): no such file or directory (error code: 2)
  file: LRATCatcher/Tests/Negative/no-such-file.lrat
-/
#guard_msgs in
lrat_stream_check (parseDimacs c1) "LRATCatcher/Tests/Negative/no-such-file.lrat"

-- empty file
/--
error: lrat_stream_check: stream check failed (LRATCatcher/Tests/Negative/empty.lrat): stream ended or block 0 malformed
reader: ASCII, 4096 lines per block, 0 blocks read
the stream ended before block 0 (no data)
-/
#guard_msgs in
lrat_stream_check (parseDimacs c1) "LRATCatcher/Tests/Negative/empty.lrat"

-- truncated certificate
/--
error: lrat_stream_check: stream check failed (LRATCatcher/Tests/Negative/cut.lrat): stream ended or block 1 malformed
reader: ASCII, 4096 lines per block, 1 block read
the stream ended after block 0 (15 actions) without the empty clause
-/
#guard_msgs in
lrat_stream_check (parseDimacs c1) "LRATCatcher/Tests/Negative/cut.lrat"

-- certificate of another formula (and the no-constant check on a failure)
/--
error: lrat_stream_check: stream check failed (examples/php43/leaf1.lrat): block 0 rejected by the checker
reader: ASCII, 4096 lines per block, 1 block read
first failing action: block 0, action 1 (line 2): RUP addition of clause 24: literals [-4], hints [1, 6]
---
info: constants unchanged
-/
#guard_msgs in
#adds_no_constant lrat_stream_check (parseDimacs c2) "examples/php43/leaf1.lrat"

-- one hint removed at line 9
/--
error: lrat_stream_check: stream check failed (.lake/stream-check-test/leaf1.hint9.lrat): block 0 rejected by the checker
reader: ASCII, 4096 lines per block, 1 block read
first failing action: block 0, action 8 (line 9): RUP addition of clause 28: literals [-3], hints [24, 26, 18, 20, 3, 5]
-/
#guard_msgs in
lrat_stream_check (parseDimacs c1) ".lake/stream-check-test/leaf1.hint9.lrat"

-- a line that does not parse
/--
error: lrat_stream_check: stream check failed (.lake/stream-check-test/leaf1.bad5.lrat): stream ended or block 0 malformed
reader: ASCII, 4096 lines per block, 0 blocks read
block 0 is malformed: line 5 does not parse (offset 3: expected: '48'): 25 x 7 0
-/
#guard_msgs in
lrat_stream_check (parseDimacs c1) ".lake/stream-check-test/leaf1.bad5.lrat"

-- binary garbage after one action
/--
error: lrat_stream_check: stream check failed (LRATCatcher/Tests/Negative/bingarbage.lrat): stream ended or block 1 malformed
reader: binary, 4096 actions per block, 1 block read
block 1 is malformed: 3 bytes do not parse as a binary action (Expected a or d got: 122); first bytes: 7a 7a 0a
-/
#guard_msgs in
lrat_stream_check (parseDimacs base) "LRATCatcher/Tests/Negative/bingarbage.lrat"

-- compacting with a certificate that is not renumbered (the plain check
-- accepts it)
/--
error: lrat_stream_check_compact: stream check failed (.lake/stream-check-test/leaf1.pad.lrat): block 1 rejected by the checker
reader: ASCII, 4096 lines per block, compaction every 1 block, 2 blocks read
first failing action: block 1, action 0 (line 4097): RUP addition of clause 24: literals [-4], hints [1, 6]
first clause id that is not the checker's position: block 1, action 0 (line 4097): clause id 24, position 23
the certificate looks not renumbered for k = 1 and block size 4096 (lratcatch-compact-renumber)
-/
#guard_msgs in
lrat_stream_check_compact (parseDimacs c1) ".lake/stream-check-test/leaf1.pad.lrat" 1

/--
info: lrat_stream_check (.lake/stream-check-test/leaf1.pad.lrat): accepted: 2 blocks (ASCII, 4096 lines per block)
-/
#guard_msgs in
lrat_stream_check (parseDimacs c1) ".lake/stream-check-test/leaf1.pad.lrat"

-- not a regular file: no second read
/--
error: lrat_stream_check: stream check failed (/dev/null): stream ended or block 0 malformed
reader: ASCII, 4096 lines per block, 0 blocks read
no second read: '/dev/null' is not a regular file (a FIFO can be read once)
-/
#guard_msgs in
lrat_stream_check (parseDimacs c1) "/dev/null"

/-! ## 5. Same verdict as the import's check -/

#eval show IO Unit from do
  let cases : List (String × String × Option Nat) :=
    [(c1, "examples/php43/leaf1.lrat", none), (c2, "examples/php43/leaf1.lrat", none),
     (c1, "examples/php43/leaf1.k1pad.lrat", some 1), (base, "examples/php43/base.bin.lrat", none),
     (c1, "LRATCatcher/Tests/Negative/no-such-file.lrat", none),
     (c1, "LRATCatcher/Tests/Negative/empty.lrat", none),
     (c1, "LRATCatcher/Tests/Negative/cut.lrat", none),
     (c1, ".lake/stream-check-test/leaf1.hint9.lrat", none),
     (c1, ".lake/stream-check-test/leaf1.bad5.lrat", none),
     (base, "LRATCatcher/Tests/Negative/bingarbage.lrat", none),
     (c1, ".lake/stream-check-test/leaf1.pad.lrat", some 1),
     (c1, ".lake/stream-check-test/leaf1.pad.lrat", none), (c1, "/dev/null", none)]
  let mut nAcc := 0
  for (cnf, path, k) in cases do
    let v ← streamCheck (parseDimacs cnf) path streamFuel k
    let run ← streamCheckCount (parseDimacs cnf) path streamFuel k
    let same := match v, run.verdict with
      | .ok (), .ok () => true
      | .error a, .error b => a == b
      | _, _ => false
    unless same do throw (IO.userError s!"{path}: verdicts differ")
    if v matches .ok () then nAcc := nAcc + 1
  unless nAcc == 4 do throw (IO.userError s!"{nAcc} accepted, expected 4")
  IO.println s!"same verdicts on {cases.length} streams ({nAcc} accepted)"

/-! ## 6. Cost of the diagnosis

  A certificate of about 25 blocks for leaf1.cnf, written here: line 1 of
  leaf1.lrat, then 100000 RUP additions of a copy of clause 3 (`4 5 6`, hint
  3), then the other lines of leaf1.lrat with every clause id from 24 on
  shifted by 100000. The clause database grows to about 100000 clauses, so
  a replay that copies it per action is quadratic. The variant
  `big.cut.lrat` lacks the last hint of its last line (the empty clause):
  the last block is rejected. The diagnosis (first read and second read)
  must take at most 10 times the accepted check plus one second, and it
  must name the last line. -/

/-- `line` of leaf1.lrat with every id from 24 on shifted by `p` (clause
    ids and hints; not the literals). -/
def shiftLine (p : Nat) (line : String) : String :=
  let sh (t : String) : String := match t.toNat? with
    | some v => if v ≥ 24 then toString (v + p) else t
    | none => t
  match line.splitOn " " with
  | id :: "d" :: rest => " ".intercalate (sh id :: "d" :: rest.map sh)
  | id :: rest =>
    let lits := rest.takeWhile (· != "0")
    " ".intercalate (sh id :: lits ++ (rest.drop lits.length).map sh)
  | [] => line

#eval show IO Unit from do
  let p := 100000
  let ls ← IO.FS.lines "examples/php43/leaf1.lrat"
  let adds := (Array.range p).map fun i => s!"{24 + i} 4 5 6 0 3 0"
  let rest := (ls.extract 1 ls.size).map (shiftLine p)
  let lines := #[ls[0]!] ++ adds ++ rest
  let write (name : String) (lines : Array String) : IO Unit :=
    IO.FS.writeFile s!".lake/stream-check-test/{name}"
      (String.join (lines.toList.map (· ++ "\n")))
  write "big.lrat" lines
  let last := lines[lines.size - 1]!
  unless last == s!"{35 + p} 0 {33 + p} {34 + p} 17 0" do
    throw (IO.userError s!"unexpected last line {last}")
  write "big.cut.lrat" (lines.set! (lines.size - 1) s!"{35 + p} 0 {33 + p} {34 + p} 0")
  let cnf := parseDimacs c1
  let t0 ← IO.monoMsNow
  let ok ← streamCheckCount cnf ".lake/stream-check-test/big.lrat" streamFuel none
  let t1 ← IO.monoMsNow
  unless ok.verdict matches .ok () do throw (IO.userError "big.lrat not accepted")
  let bad ← streamCheckCount cnf ".lake/stream-check-test/big.cut.lrat" streamFuel none
  let diag ← streamDiagnose cnf ".lake/stream-check-test/big.cut.lrat" none bad
  let t2 ← IO.monoMsNow
  let acc := t1 - t0
  let dia := t2 - t1
  let rejected := match bad.verdict with
    | .error e => e == s!"block {bad.blocks - 1} rejected by the checker"
    | .ok () => false
  unless rejected do
    throw (IO.userError "big.cut.lrat: not rejected in its last block")
  unless diag.any (·.startsWith s!"first failing action: block {bad.blocks - 1}, action \
      {(lines.size - 1) % 4096} (line {lines.size}): ") do
    throw (IO.userError s!"big.cut.lrat: {diag}")
  unless dia ≤ 10 * acc + 1000 do
    throw (IO.userError s!"diagnosis took {dia} ms, the accepted check {acc} ms")
  IO.println s!"big.lrat: {ok.blocks} blocks, {lines.size} lines; accepted check {acc} ms, \
    check and diagnosis of big.cut.lrat {dia} ms (bound {10 * acc + 1000} ms)"

#eval IO.println "StreamCheckCmdTest: the module ran to its end"

end LRATCatcher.Tests.StreamCheckCmdTest
