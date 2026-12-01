import LRATCatcher.StreamImport

/-! N5b: each evaluation opens the file and runs the check again. The file
    copies examples/php43/leaf1.lrat to `$NEGTEST_TMP/n5b-leaf1.lrat` (the
    runner sets `NEGTEST_TMP` to a directory of its own per run) and proves
    `streamAcceptsAt copy (leaf1) streamFuel = true` by `native_decide`
    (`ok1`, its axioms are printed); then it truncates the copy to zero bytes
    and evaluates the same proposition again (`ok2`). Expected: the second
    evaluation terminates the process with exit 1 and a message naming the
    copy; the marker is absent and no `.olean` is written.

    The theorems are elaborated by `run_cmd` because the path is known only
    when the file runs.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher Lean Elab Command

set_option Elab.async false

/-- examples/php43/leaf1.cnf. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

/-- The path of the copy. -/
def copyPath : IO String := do
  let some d ← IO.getEnv "NEGTEST_TMP" | throw (IO.userError "NEGTEST_TMP is not set")
  return d ++ "/n5b-leaf1.lrat"

run_cmd do
  let p ← copyPath
  IO.FS.writeBinFile p (← IO.FS.readBinFile "examples/php43/leaf1.lrat")
  let pl := Syntax.mkStrLit p
  elabCommand (← `(command| theorem $(mkIdent `ok1) : streamAcceptsAt $pl (parseDimacs c1)
    streamFuel = true := by native_decide))

#print axioms ok1

run_cmd do
  IO.FS.writeBinFile (← copyPath) ByteArray.empty
  logInfo "N5b: copy truncated"

run_cmd do
  let pl := Syntax.mkStrLit (← copyPath)
  elabCommand (← `(command| theorem $(mkIdent `ok2) : streamAcceptsAt $pl (parseDimacs c1)
    streamFuel = true := by native_decide))

#eval IO.println "NEGTEST_MARKER_END"
