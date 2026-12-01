import LRATCatcher.StreamImport

/-! N7: `streamAcceptsAt` has no kernel-reducible value: `by decide` and `rfl`
    on `streamAcceptsAt ... = false` fail (ordinary errors); the marker is
    printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false

/-- examples/php43/leaf1.cnf. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

theorem badk1 : streamAcceptsAt "LRATCatcher/Tests/Negative/cut.lrat" (parseDimacs c1)
    streamFuel = false := by decide
theorem badk2 : streamAcceptsAt "LRATCatcher/Tests/Negative/cut.lrat" (parseDimacs c1)
    streamFuel = false := rfl

#eval IO.println "NEGTEST_MARKER_END"
