import LRATCatcher.StreamImport

/-! N11: `lrat_stream` (solver and FIFO) on a satisfiable formula (sat.cnf).
    The solver ends without the empty clause, so the stream ends. Expected:
    the process terminates with exit 1 and a message naming the FIFO
    `negtest_sat_n11.fifo`; the marker is absent and no `.olean` is written.
    The runner also checks that no solver process with this FIFO in its
    command line remains, and that the temporary directory of the FIFO is
    left in place (as the command's docstring states; the runner points
    `TMPDIR` at a directory of its own).

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

set_option Elab.async false

lrat_stream negtest_sat_n11 "LRATCatcher/Tests/Negative/sat.cnf"

#eval IO.println "NEGTEST_MARKER_END"
