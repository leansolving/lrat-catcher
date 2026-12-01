import LRATCatcher.StreamImport

/-! N3h: `lrat_stream_cnf_compact` with a certificate renumbered for another
    compaction interval: examples/php43/leaf1.k2b4.lrat (renumbered for
    compaction after every second block of 4 lines) with k = 1, run with
    LRATCATCHER_STREAM_BLOCK=4. Expected: the process terminates with exit 1
    and a message naming the path and the reason; the marker is absent and no
    `.olean` is written. (N10 is the accepting counterpart with the matching
    certificate.)

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false

/-- examples/php43/leaf1.cnf. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

lrat_stream_cnf_compact bad (parseDimacs c1) "examples/php43/leaf1.k2b4.lrat" 1

#eval IO.println "NEGTEST_MARKER_END"
