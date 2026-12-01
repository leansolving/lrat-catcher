import LRATCatcher.StreamImport

/-! N9: the PHP(7,6) certificate with extension variables
    (examples/php76factor/factor.lrat, 780 additions) through
    `lrat_stream_cnf`, run by scripts/soundness_tests.sh with
    LRATCATCHER_STREAM_BLOCK=1 (one line per block). Expected: the import
    succeeds; the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

set_option Elab.async false

lrat_stream_cnf php76_factor_b1
  (LRATCatcher.parseDimacs (include_str "../../../examples/php76factor/base.cnf"))
  "examples/php76factor/factor.lrat"

#print axioms php76_factor_b1

-- the reader with the same block size: one block per line (976 lines)
#eval show IO Unit from do
  let b ← LRATCatcher.streamReadBlocks "examples/php76factor/factor.lrat"
  IO.println s!"N9 blocks: {b.size}"

#eval IO.println "NEGTEST_MARKER_END"
