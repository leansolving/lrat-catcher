import LRATCatcher.StreamImport

/-! N3g: as N3c (`streamAcceptsAt` on the truncated certificate by
    `native_decide`), but with `Elab.async true`, so the proof may be
    elaborated in a background task. Expected: the process terminates with
    exit 1 and a message naming the path and the reason; no `.olean` is
    written. The marker may or may not be printed (it is elaborated before
    the task may have run).

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async true

/-- examples/php43/leaf1.cnf. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

theorem bad : streamAcceptsAt "LRATCatcher/Tests/Negative/cut.lrat" (parseDimacs c1)
    streamFuel = true := by native_decide

#eval IO.println "NEGTEST_MARKER_END"
