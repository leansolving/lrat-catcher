import LRATCatcher.StreamImport

/-! N3e: a valid certificate of another formula: leaf1.lrat against leaf2.
    Expected: the process terminates with exit 1 and a message
    naming the path and the reason; the marker is absent and no `.olean` is
    written.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false

/-- examples/php43/leaf1.cnf. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

/-- examples/php43/leaf2.cnf. -/
def c2 : String := "p cnf 12 23\n-1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

theorem bad : streamAcceptsAt "examples/php43/leaf1.lrat" (parseDimacs c2)
    streamFuel = true := by native_decide

#eval IO.println "NEGTEST_MARKER_END"
