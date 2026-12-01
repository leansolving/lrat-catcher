import LRATCatcher.Reflect

/-! N13: the statement check of `elabTheoremChecked` with `Elab.async` at
    its default (true under the frontend) and outside `#guard_msgs`: a
    `macro_rules` for the DIMACS string literal (native mode) and one for a
    variable numeral (kernel mode) make `lrat_reflect` fail with the
    statement error. No constant with the theorem's name as prefix remains;
    as a positive control the same search finds the constants of `ctl`. Logs
    `N13_ABSENT_CHECKED` only when both searches ran as expected. Expected:
    exit 1 (the two command errors), the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

lrat_reflect ctl "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

section
local macro_rules | `("p cnf 2 2\n1 0\n-2 0\n") => `("p cnf 1 2\n1 0\n-1 0\n")
lrat_reflect stringDrift "LRATCatcher/Tests/drift.cnf" "LRATCatcher/Tests/drift.lrat"
end

section
local macro_rules | `(nat_lit 1) => `(nat_lit 0)
lrat_reflect +kernel kernelDrift "LRATCatcher/Tests/drift.cnf" "LRATCatcher/Tests/drift.lrat"
end

open Lean in
/-- The constants of the environment whose name has prefix `p`. -/
def withPrefix (env : Environment) (p : Name) : List Name :=
  env.constants.toList.filterMap fun (c, _) => if p.isPrefixOf c then some c else none

open Lean in
run_meta do
  let env ← getEnv
  let ctl := withPrefix env `ctl
  if ctl.isEmpty then throwError "control: the search found no constant for ctl"
  for n in [`stringDrift, `kernelDrift] do
    let found := withPrefix env n
    unless found.isEmpty do throwError "constants remain for {n}: {found}"
  logInfo m!"N13_ABSENT_CHECKED (control found {ctl})"

#eval IO.println "NEGTEST_MARKER_END"
