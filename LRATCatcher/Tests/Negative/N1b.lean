import LRATCatcher.StreamImport

/-! N1b (regression test; under the earlier design this module, compiled once
    per certificate file, was the first of two that derived `False`): a
    `native_decide` theorem about `certFeed 0`. Neither the feed constant nor
    its implementation exists. Expected: unknown identifiers, marker printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false
set_option autoImplicit false

theorem a : (certFeed 0).map Array.size = some 1 := by native_decide
theorem a' : (LRATCatcher.certFeed 0).map Array.size = some 1 := by native_decide
#check LRATCatcher.certFeedImpl

#eval IO.println "NEGTEST_MARKER_END"
