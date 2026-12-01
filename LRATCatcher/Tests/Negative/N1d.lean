import LRATCatcher.StreamImport

/-! N1d (regression test; under the earlier design one `native_decide` that
    reads `certFeed 0` twice derived `False`): the constant no longer exists.
    Expected: unknown identifier `certFeed`; the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false
set_option autoImplicit false

theorem t : ((certFeed 0).isSome && [0].all (fun i => (certFeed i).isNone)) = true := by
  native_decide

#eval IO.println "NEGTEST_MARKER_END"
