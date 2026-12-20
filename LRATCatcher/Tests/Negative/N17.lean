import LRATCatcher.RupCmd

/-! N17: the kernel-mode commands under `-Ddebug.skipKernelTC=true` on the
    command line (the file itself sets no option; scripts/soundness_tests.sh
    passes it with `CASE_LEAN_ARGS`). Each command below fails, since the
    option is in effect (`checkKernelTC`):

    * `dRup`: `lrat_reflect_cnf +rup` on a satisfiable term (`fakeN17`, the
      `fakeN16` of N16) with the certificate of `tiny.cnf`;
    * `dKernel`: `lrat_reflect_cnf +kernel` on the same term;
    * `dForged`: `lrat_reflect +kernel` on a satisfiable file (`sat.cnf`)
      with a forged certificate (`forged.lrat`).

    No constant with one of these names as prefix remains; as a positive
    control the same search finds `ctlN17`. Logs `N17_ABSENT_CHECKED` only
    when all searches ran as expected. Expected: exit 1 (the commands
    error), the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

def ctlN17 : Nat := 1

/-- `tiny.cnf` with its last clause replaced by a copy of the first
    (satisfiable: atoms 0 and 1 true). -/
def fakeN17 : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)], .ofLiterals [(0, true), (1, true)]] }

lrat_reflect_cnf +rup dRup (fakeN17) "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

lrat_reflect_cnf +kernel dKernel (fakeN17) "LRATCatcher/Tests/tiny.lrat"

lrat_reflect +kernel dForged "LRATCatcher/Tests/Negative/sat.cnf"
  "LRATCatcher/Tests/Negative/forged.lrat"

open Lean in
/-- The constants of the environment whose name has prefix `p`. -/
def withPrefix (env : Environment) (p : Name) : List Name :=
  env.constants.toList.filterMap fun (c, _) => if p.isPrefixOf c then some c else none

open Lean in
run_meta do
  let env ← getEnv
  unless (withPrefix env `ctlN17).contains `ctlN17 do
    throwError "control: the search did not find ctlN17"
  for n in [`dRup, `dKernel, `dForged] do
    let found := withPrefix env n
    unless found.isEmpty do throwError "constants remain for {n}: {found}"
  logInfo m!"N17_ABSENT_CHECKED"

#eval IO.println "NEGTEST_MARKER_END"
