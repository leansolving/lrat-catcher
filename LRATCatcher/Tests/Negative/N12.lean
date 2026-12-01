import LRATCatcher.StreamImport

/-! N12: `lrat_stream` with a solver that exits at once without opening the
    FIFO (the runner sets `LRATCATCHER_SOLVER=false`) on an unsatisfiable
    formula. The `sh` wrapper holds the FIFO's write end until the solver
    exits, so the reader sees the end of the stream. Expected, within the
    runner's short timeout (not a hang): the process terminates with exit 1
    and a message naming the FIFO `negtest_false_n12.fifo`; the marker is
    absent and no `.olean` is written.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

set_option Elab.async false

lrat_stream negtest_false_n12 "examples/php43/base.cnf"

#eval IO.println "NEGTEST_MARKER_END"
