import LRATCatcher.Reflect
import LRATCatcher.StreamImport

/-! N14: the axiom check of the commands (`elabTheoremGuarded`) with
    `Elab.async` at its default (true under the frontend) and outside
    `#guard_msgs`. Each command below fails with the axiom error:

    * `p1`: option `debug.proofAsSorry` (`set_option … in`), `sorryAx`;
    * `p2`, `p3`: a handler rewrites `native_decide` to `sorry` (stream and
      native mode), `sorryAx`;
    * `p4`: a handler rewrites `native_decide` to `exact userTrue _`, an
      axiom declared here;
    * `fakeOwn`: as `p4` with an axiom declared beforehand under the name
      that the command's own native-evaluation axiom would have
      (`fakeOwn._native.…`); it is not new, so it is not the command's own;
    * `p6`: kernel mode, a handler rewrites `decide +kernel` to
      `native_decide`;
    * `p7`: kernel mode (`lrat_reflect_cnf +kernel`), the user statement
      `tinyAx` depends on an axiom named `Lean.trustCompiler`, the name of
      a global native-evaluation axiom of earlier Lean versions (none of
      `globalNativeAxioms` exists in Lean v4.36.0, so it is declared here);
      the rule is by name, also for axioms of the statement.

    No constant with one of the theorem names as prefix remains, except the
    declared axiom `fakeOwn._native.native_decide.ax_1_1`; as a positive
    control the same search finds the constants of `ctl`. Logs
    `N14_ABSENT_CHECKED` only when the searches ran as expected. Expected:
    exit 1 (the command errors), the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

lrat_reflect ctl "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

def tinyDef : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)], .ofLiterals [(0, false), (1, false)]] }

set_option debug.proofAsSorry true in
lrat_reflect p1 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

section
local macro_rules | `(tactic| native_decide) => `(tactic| sorry)
lrat_stream_cnf p2 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
lrat_reflect_cnf p3 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
end

axiom userTrue (b : Bool) : b = true

section
local macro_rules | `(tactic| native_decide) => `(tactic| exact userTrue _)
lrat_reflect p4 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
end

axiom fakeOwn._native.native_decide.ax_1_1 (b : Bool) : b = true

section
local macro_rules | `(tactic| native_decide) => `(tactic| exact fakeOwn._native.native_decide.ax_1_1 _)
lrat_reflect fakeOwn "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
end

section
local macro_rules | `(tactic| decide +kernel) => `(tactic| native_decide)
lrat_reflect +kernel p6 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
end

open Lean in
/-- The constants of the environment whose name has prefix `p`. -/
def withPrefix (env : Environment) (p : Name) : List Name :=
  env.constants.toList.filterMap fun (c, _) => if p.isPrefixOf c then some c else none

axiom Lean.trustCompiler : True

/-- `tinyDef`, through a function applied to `Lean.trustCompiler`. -/
def tinyAx : Std.Sat.CNF Nat := (fun (_ : True) => tinyDef) Lean.trustCompiler

lrat_reflect_cnf +kernel p7 (tinyAx) "LRATCatcher/Tests/tiny.lrat"

open Lean in
run_meta do
  let env ← getEnv
  let ctl := withPrefix env `ctl
  if ctl.isEmpty then throwError "control: the search found no constant for ctl"
  for n in [`p1, `p2, `p3, `p4, `p6, `p7] do
    let found := withPrefix env n
    unless found.isEmpty do throwError "constants remain for {n}: {found}"
  let fake := withPrefix env `fakeOwn
  unless fake == [`fakeOwn._native.native_decide.ax_1_1] do
    throwError "constants for fakeOwn: {fake}"
  logInfo m!"N14_ABSENT_CHECKED (control found {ctl})"

#eval IO.println "NEGTEST_MARKER_END"
