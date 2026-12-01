import LRATCatcher.StreamImport

/-!
  StreamFifoTest — zero-storage streaming check of PHP(4,3) through a
  FIFO. The certificate stream is read from the fixed path
  `.lake/stream-test/cert.fifo` (relative to the package root), which must be
  a FIFO fed by a running solver; run it via `scripts/stream_fifo.sh`, which
  creates the FIFO, starts the solver, and stress-tests repeated runs. A
  plain `lake build` of this module without that setup fails (the path is
  missing or not a FIFO).
  Trust base: 3 standard axioms + ONE `native_decide` axiom for the whole
  streamed check (`#print axioms` below).
-/

namespace LRATCatcher.Tests.StreamFifoTest

def base : String := "p cnf 12 22\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

-- the stream must come through a FIFO, not a regular file
#eval show IO Unit from do
  let m ← System.FilePath.metadata ".lake/stream-test/cert.fifo"
  unless m.type == .other do
    throw (IO.userError ".lake/stream-test/cert.fifo is not a FIFO")

lrat_stream_cnf php43_stream (LRATCatcher.parseDimacs base) ".lake/stream-test/cert.fifo"

#print axioms php43_stream

end LRATCatcher.Tests.StreamFifoTest
