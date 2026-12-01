import LRATCatcher.Reflect
import LRATCatcher.Cover
import LRATCatcher.StreamImport
import LRATCatcher.Tests.TestSupport

/-!
  The commands run the DIMACS and iCNF validators (`validateDimacs`,
  `validateICnf`) on the files they read. `ValidateTest` checks the
  validators themselves; this module checks that every command that reads a
  DIMACS or iCNF file calls them: on a malformed file each command fails with
  the validator's error and adds no theorem (`#rejects`, TestSupport).

  The malformed DIMACS files (`malformed/*.cnf`: a `c` in mid-line, a header
  `p cnf 1`, a SATLIB `%` line, an `_` digit separator) are read by
  `parseDimacs` as the two clauses `x` and `¬x`, which `malformed/unsat2.lrat`
  refutes (positive controls below), so a native or kernel command that
  skipped the validator would add a theorem about a formula the file does
  not state. The malformed iCNF files (`malformed/*.icnf`: a `p cnf` header,
  a non-integer token, a token after the `0`, a `%` line) are read by
  `parseICnf` as the cubes of `examples/php43/cubes.icnf`, so the cover
  commands without the validator would succeed.

  `lrat_decide` and `lrat_stream` fail before the solver is started, so this
  module needs no solver. The `lrat_stream` cases come last: without the
  validator the solver would reject the file and the failed stream would end
  the Lean process.
-/

namespace LRATCatcher.Tests.CommandValidateTest

open Lean Elab Command

/-- The validator rejects the file at `path`, and the certificate at `cert`
    refutes what `parseDimacs` reads from it. -/
def lenientReadRefuted (path cert : String) : CommandElabM Unit := do
  let s ← IO.FS.readFile path
  let c ← IO.FS.readFile cert
  if let .ok _ := checkDimacsText path s then throwError "{path}: the validator accepts it"
  unless checkLrat s c do throwError "{path}: the certificate does not refute the lenient reading"

/-- The validator rejects the iCNF file at `path`, and `parseICnf` reads it as
    the cubes of `ref`. -/
def lenientCubesEqual (path ref : String) : CommandElabM Unit := do
  let s ← IO.FS.readFile path
  if let .ok _ := checkICnfText path s then throwError "{path}: the validator accepts it"
  unless parseICnf s == parseICnf (← IO.FS.readFile ref) do
    throwError "{path}: parseICnf reads other cubes than {ref}"

-- positive controls
run_cmd lenientReadRefuted "LRATCatcher/Tests/malformed/midline.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
run_cmd lenientReadRefuted "LRATCatcher/Tests/malformed/header.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
run_cmd lenientReadRefuted "LRATCatcher/Tests/malformed/percent.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
run_cmd lenientReadRefuted "LRATCatcher/Tests/malformed/underscore.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
run_cmd lenientCubesEqual "LRATCatcher/Tests/malformed/header.icnf" "examples/php43/cubes.icnf"
run_cmd lenientCubesEqual "LRATCatcher/Tests/malformed/token.icnf" "examples/php43/cubes.icnf"
run_cmd lenientCubesEqual "LRATCatcher/Tests/malformed/tail.icnf" "examples/php43/cubes.icnf"
run_cmd lenientCubesEqual "LRATCatcher/Tests/malformed/percent.icnf" "examples/php43/cubes.icnf"

-- clean controls: the well-formed file with the same certificate is accepted
lrat_reflect wellformed_r "LRATCatcher/Tests/malformed/wellformed.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
lrat_reflect +kernel wellformed_rk "LRATCatcher/Tests/malformed/wellformed.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
lrat_cover_reflect wellformed_c "examples/php43/base.cnf" "examples/php43/cubes.icnf"
  "examples/php43/leaf" "examples/php43/cover.lrat"

/-! ## `lrat_reflect`, native and kernel mode -/

#rejects midline_r "malformed/midline.cnf:2: non-integer token 'c' in clause line" in
  lrat_reflect midline_r "LRATCatcher/Tests/malformed/midline.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
#rejects header_r "malformed/header.cnf:1: malformed header (expected 'p cnf <vars> <clauses>'): 'p cnf 1'" in
  lrat_reflect header_r "LRATCatcher/Tests/malformed/header.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
#rejects percent_r "malformed/percent.cnf:3: unrecognized line (not a comment, header, or clause): '%'" in
  lrat_reflect percent_r "LRATCatcher/Tests/malformed/percent.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
#rejects underscore_r "malformed/underscore.cnf:2: non-integer token '1_0' in clause line" in
  lrat_reflect underscore_r "LRATCatcher/Tests/malformed/underscore.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"

#rejects midline_rk "malformed/midline.cnf:2: non-integer token 'c' in clause line" in
  lrat_reflect +kernel midline_rk "LRATCatcher/Tests/malformed/midline.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
#rejects header_rk "malformed/header.cnf:1: malformed header (expected 'p cnf <vars> <clauses>'): 'p cnf 1'" in
  lrat_reflect +kernel header_rk "LRATCatcher/Tests/malformed/header.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
#rejects percent_rk "malformed/percent.cnf:3: unrecognized line (not a comment, header, or clause): '%'" in
  lrat_reflect +kernel percent_rk "LRATCatcher/Tests/malformed/percent.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"
#rejects underscore_rk "malformed/underscore.cnf:2: non-integer token '1_0' in clause line" in
  lrat_reflect +kernel underscore_rk "LRATCatcher/Tests/malformed/underscore.cnf" "LRATCatcher/Tests/malformed/unsat2.lrat"

/-! ## `lrat_decide`, native and kernel mode (the solver is not started) -/

#rejects midline_d "malformed/midline.cnf:2: non-integer token 'c' in clause line" in
  lrat_decide midline_d "LRATCatcher/Tests/malformed/midline.cnf"
#rejects header_d "malformed/header.cnf:1: malformed header (expected 'p cnf <vars> <clauses>'): 'p cnf 1'" in
  lrat_decide header_d "LRATCatcher/Tests/malformed/header.cnf"
#rejects percent_d "malformed/percent.cnf:3: unrecognized line (not a comment, header, or clause): '%'" in
  lrat_decide percent_d "LRATCatcher/Tests/malformed/percent.cnf"
#rejects underscore_d "malformed/underscore.cnf:2: non-integer token '1_0' in clause line" in
  lrat_decide underscore_d "LRATCatcher/Tests/malformed/underscore.cnf"

#rejects midline_dk "malformed/midline.cnf:2: non-integer token 'c' in clause line" in
  lrat_decide +kernel midline_dk "LRATCatcher/Tests/malformed/midline.cnf"
#rejects header_dk "malformed/header.cnf:1: malformed header (expected 'p cnf <vars> <clauses>'): 'p cnf 1'" in
  lrat_decide +kernel header_dk "LRATCatcher/Tests/malformed/header.cnf"
#rejects percent_dk "malformed/percent.cnf:3: unrecognized line (not a comment, header, or clause): '%'" in
  lrat_decide +kernel percent_dk "LRATCatcher/Tests/malformed/percent.cnf"
#rejects underscore_dk "malformed/underscore.cnf:2: non-integer token '1_0' in clause line" in
  lrat_decide +kernel underscore_dk "LRATCatcher/Tests/malformed/underscore.cnf"

/-! ## `lrat_cover_reflect`: malformed base, malformed cubes -/

#rejects midline_c "malformed/midline.cnf:2: non-integer token 'c' in clause line" in
  lrat_cover_reflect midline_c "LRATCatcher/Tests/malformed/midline.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects header_c "malformed/header.cnf:1: malformed header (expected 'p cnf <vars> <clauses>'): 'p cnf 1'" in
  lrat_cover_reflect header_c "LRATCatcher/Tests/malformed/header.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects percent_c "malformed/percent.cnf:3: unrecognized line (not a comment, header, or clause): '%'" in
  lrat_cover_reflect percent_c "LRATCatcher/Tests/malformed/percent.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects underscore_c "malformed/underscore.cnf:2: non-integer token '1_0' in clause line" in
  lrat_cover_reflect underscore_c "LRATCatcher/Tests/malformed/underscore.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"

#rejects hdrcubes_c "malformed/header.icnf:1: malformed header (expected 'p inccnf'): 'p cnf 1 2'" in
  lrat_cover_reflect hdrcubes_c "examples/php43/base.cnf" "LRATCatcher/Tests/malformed/header.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects tokcubes_c "malformed/token.icnf:1: non-integer token 'x' in cube line" in
  lrat_cover_reflect tokcubes_c "examples/php43/base.cnf" "LRATCatcher/Tests/malformed/token.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects tailcubes_c "malformed/tail.icnf:1: cube line does not end with 0" in
  lrat_cover_reflect tailcubes_c "examples/php43/base.cnf" "LRATCatcher/Tests/malformed/tail.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects pctcubes_c "malformed/percent.icnf:2: unrecognized line (not a comment, header, or cube): '%'" in
  lrat_cover_reflect pctcubes_c "examples/php43/base.cnf" "LRATCatcher/Tests/malformed/percent.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"

/-! ## `lrat_cover_reflect_cnf`: malformed cubes -/

/-- The formula of `examples/php43/base.cnf`. -/
def php43Base : Std.Sat.CNF Nat := LRATCatcher.parseDimacs
  "p cnf 12 22\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

-- clean control
lrat_cover_reflect_cnf wellformed_cc (php43Base) "examples/php43/cubes.icnf"
  "examples/php43/leaf" "examples/php43/cover.lrat"

#rejects hdrcubes_cc "malformed/header.icnf:1: malformed header (expected 'p inccnf'): 'p cnf 1 2'" in
  lrat_cover_reflect_cnf hdrcubes_cc (php43Base) "LRATCatcher/Tests/malformed/header.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects tokcubes_cc "malformed/token.icnf:1: non-integer token 'x' in cube line" in
  lrat_cover_reflect_cnf tokcubes_cc (php43Base) "LRATCatcher/Tests/malformed/token.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects tailcubes_cc "malformed/tail.icnf:1: cube line does not end with 0" in
  lrat_cover_reflect_cnf tailcubes_cc (php43Base) "LRATCatcher/Tests/malformed/tail.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects pctcubes_cc "malformed/percent.icnf:2: unrecognized line (not a comment, header, or cube): '%'" in
  lrat_cover_reflect_cnf pctcubes_cc (php43Base) "LRATCatcher/Tests/malformed/percent.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"

/-! ## `lrat_dimacs_def` (the generators emit it with the embedded DIMACS text) -/

#rejects midline_def "lrat_dimacs_def:2: non-integer token 'c' in clause line" in
  lrat_dimacs_def midline_def "p cnf 1 2\n1 c 0 -1 0\n"
#rejects header_def "lrat_dimacs_def:1: malformed header (expected 'p cnf <vars> <clauses>'): 'p cnf 1'" in
  lrat_dimacs_def header_def "p cnf 1\n1 0\n-1 0\n"
#rejects percent_def "lrat_dimacs_def:3: unrecognized line (not a comment, header, or clause): '%'" in
  lrat_dimacs_def percent_def "p cnf 1 2\n1 0\n%\n-1 0\n"
#rejects underscore_def "lrat_dimacs_def:2: non-integer token '1_0' in clause line" in
  lrat_dimacs_def underscore_def "p cnf 10 2\n1_0 0\n-10 0\n"

/-! ## `lrat_stream` (last: see the module docstring) -/

#rejects midline_s "malformed/midline.cnf:2: non-integer token 'c' in clause line" in
  lrat_stream midline_s "LRATCatcher/Tests/malformed/midline.cnf"
#rejects header_s "malformed/header.cnf:1: malformed header (expected 'p cnf <vars> <clauses>'): 'p cnf 1'" in
  lrat_stream header_s "LRATCatcher/Tests/malformed/header.cnf"
#rejects percent_s "malformed/percent.cnf:3: unrecognized line (not a comment, header, or clause): '%'" in
  lrat_stream percent_s "LRATCatcher/Tests/malformed/percent.cnf"
#rejects underscore_s "malformed/underscore.cnf:2: non-integer token '1_0' in clause line" in
  lrat_stream underscore_s "LRATCatcher/Tests/malformed/underscore.cnf"

end LRATCatcher.Tests.CommandValidateTest
