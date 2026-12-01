import LRATCatcher.StreamImport

/-! N4a: `streamAcceptsAt p (leaf1) streamFuel = false` by `native_decide`
    with a valid certificate. The evaluation returns `true`, so
    `native_decide` fails with an ordinary error and adds no native axiom.
    The check searches the environment for every constant with prefix
    `bad._native` (the axiom is `ax_1` or `ax_1_1`, depending on
    `Elab.async`); as a positive control the same search must find the
    native axiom of `ctl`. It logs `N4A_NO_NATIVE_AXIOM_CHECKED` only when
    it ran, found the control and found nothing for `bad`; the runner
    requires that line. The marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open LRATCatcher

set_option Elab.async false

/-- examples/php43/leaf1.cnf. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

theorem bad : streamAcceptsAt "examples/php43/leaf1.lrat" (parseDimacs c1) streamFuel = false := by
  native_decide

/-- Positive control: a theorem that does get a native axiom. -/
theorem ctl : (2 : Nat) + 2 = 4 := by native_decide

open Lean in
/-- The constants of the environment whose name has prefix `p`. -/
def withPrefix (env : Environment) (p : Name) : List Name :=
  env.constants.toList.filterMap fun (c, _) => if p.isPrefixOf c then some c else none

open Lean in
run_meta do
  let env ← getEnv
  let ctlAx := withPrefix env `ctl._native
  if ctlAx.isEmpty then
    throwError "control: the search found no native axiom for ctl"
  let badAx := withPrefix env `bad._native
  unless badAx.isEmpty do
    throwError "a native axiom was added for bad: {badAx}"
  logInfo m!"N4A_NO_NATIVE_AXIOM_CHECKED (control found {ctlAx})"

#eval IO.println "NEGTEST_MARKER_END"
