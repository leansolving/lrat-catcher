import LRATCatcher.StreamImport

/-! N10: a positive control for the compacting path with renumbered blocks:
    examples/php43/leaf1.k1b4.lrat (leaf1.lrat renumbered for compaction
    after every block of 4 lines) through `lrat_stream_cnf_compact` with
    k = 1, run by scripts/soundness_tests.sh with
    LRATCATCHER_STREAM_BLOCK=4 (4 blocks, 3 compactions before the refuting
    block). Expected: the import succeeds; the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false

/-- examples/php43/leaf1.cnf. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

lrat_stream_cnf_compact leaf1_k1b4 (parseDimacs c1) "examples/php43/leaf1.k1b4.lrat" 1

#print axioms leaf1_k1b4

#eval IO.println "NEGTEST_MARKER_END"
