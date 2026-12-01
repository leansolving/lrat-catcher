import LRATCatcher.StreamImport

/-! N1a (regression test; under the earlier design this derived `False`):
    two `native_decide` theorems about the same term `certFeed 0` of the
    shared feed constant. The constant no longer exists. Expected: unknown
    identifier `certFeed`; the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false
set_option autoImplicit false

theorem t1 : (certFeed 0).isSome = true := by native_decide
theorem t2 : (certFeed 0).isSome = false := by native_decide

#eval IO.println "NEGTEST_MARKER_END"
