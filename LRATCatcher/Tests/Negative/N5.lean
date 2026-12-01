import LRATCatcher.StreamImport

/-! N5: the same proposition with a valid certificate (a regular file that
    does not change) evaluated by two `native_decide` calls in one file.
    Expected: both succeed, exit 0, two native axioms, the marker is printed.
    N5b shows that the second evaluation reads the file again.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false

/-- examples/php43/leaf1.cnf. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

theorem ok1 : streamAcceptsAt "examples/php43/leaf1.lrat" (parseDimacs c1)
    streamFuel = true := by native_decide
theorem ok2 : streamAcceptsAt "examples/php43/leaf1.lrat" (parseDimacs c1)
    streamFuel = true := by native_decide
theorem ok : (parseDimacs c1).Unsat ∧ (parseDimacs c1).Unsat :=
  ⟨streamAcceptsAt_sound _ _ _ ok1, streamAcceptsAt_sound _ _ _ ok2⟩

#print axioms ok

#eval IO.println "NEGTEST_MARKER_END"
