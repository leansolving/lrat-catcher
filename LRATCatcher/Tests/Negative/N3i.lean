import LRATCatcher.StreamImport

/-! N3i: binary data with garbage through `native_decide`: bingarbage.lrat
    is the first action of examples/php43/base.bin.lrat (13 bytes) followed
    by `zz\n`. Expected: the process terminates with exit 1 and a message
    naming the path and the reason (block 0 is the one action, block 1 is
    malformed); the marker is absent and no `.olean` is written.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false

theorem bad : streamAcceptsAt "LRATCatcher/Tests/Negative/bingarbage.lrat"
    (parseDimacs (include_str "../../../examples/php43/base.cnf")) streamFuel = true := by
  native_decide

#eval IO.println "NEGTEST_MARKER_END"
