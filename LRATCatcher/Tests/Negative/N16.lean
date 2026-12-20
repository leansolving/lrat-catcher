import LRATCatcher.RupCmd

/-! N16: negative controls of the RUP-only kernel checker (`lrat_reflect +rup`,
    `lrat_reflect_cnf +rup`) with `Elab.async` at its default and outside
    `#guard_msgs`. Each command below fails:

    * `forgedFile`: a satisfiable formula (`sat.cnf`) with a forged
      certificate (`forged.lrat`: the empty clause from hints 1, 2);
    * `dropFile`, `dropTerm`: the certificate of `tiny.cnf` against `tiny.cnf`
      without its first clause (`tiny_drop.cnf`; file and term mode); the
      emitter's renumbering fails: step 7 uses the hint 4, which is not a
      clause id of a formula with 3 clauses;
    * `altFile`: the certificate of `tiny.cnf` against `tiny_alt.cnf`, the
      same number of clauses with the third one altered; the emitter's RUP
      check of step 5 fails;
    * `fakeTerm`, `fakeLen`: a satisfiable user term that differs from the
      DIMACS file `tiny.cnf` given with it (`fakeTerm`: the last clause
      replaced, `fakeLen`: the last clause dropped); the emitter builds a
      valid refutation of the file; the kernel rejects the input check
      `name.inp` (literal sets and number of clauses), and the command names
      the file in its error (`fakeList` below: the same with a list term);
    * `driftFile`: a syntax handler changes the elaborated statement of file
      mode (atom 1 becomes atom 0); the statement check rejects it;
    * `ratFile`, `ratTerm`: a certificate with RAT steps (`rat.lrat`);
    * `zeroFile`, `zeroTerm`: chunk size 0;
    * `sectTerm`, `macroTerm` (term mode): a section variable included in
      the theorem (`include`), and a local `macro_rules` that replaces the
      generated `theorem` command by `theorem n (_ : Unit) : True`; the
      final type is not the type of the kernel-checked `name.unsat`;
    * `q16`: a private declaration `q16.tree` exists, so the auxiliary
      constant `q16.tree` cannot be added (checked before anything is
      added);
    * `skipRup`, `skipKernel`: `set_option debug.skipKernelTC true in`
      before `lrat_reflect_cnf +rup` and `lrat_reflect_cnf +kernel` on a
      satisfiable term (`fakeN16`); the commands refuse to run under the
      option (`N17.lean` covers `-Ddebug.skipKernelTC=true`).

    No constant with one of these names as prefix remains; as a positive
    control the same search finds the constants of `ctlRup`. Logs
    `N16_ABSENT_CHECKED` only when all searches ran as expected. Expected:
    exit 1 (the command errors), the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

lrat_reflect +rup ctlRup "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat" 1

lrat_reflect +rup forgedFile "LRATCatcher/Tests/Negative/sat.cnf"
  "LRATCatcher/Tests/Negative/forged.lrat"

lrat_reflect +rup dropFile "LRATCatcher/Tests/Negative/tiny_drop.cnf"
  "LRATCatcher/Tests/tiny.lrat"

lrat_reflect +rup altFile "LRATCatcher/Tests/Negative/tiny_alt.cnf"
  "LRATCatcher/Tests/tiny.lrat"

def tinyDropN16 : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, false), (1, true)], .ofLiterals [(0, true), (1, false)],
                 .ofLiterals [(0, false), (1, false)]] }

lrat_reflect_cnf +rup dropTerm (tinyDropN16) "LRATCatcher/Tests/Negative/tiny_drop.cnf"
  "LRATCatcher/Tests/tiny.lrat"

def tinyN16 : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)], .ofLiterals [(0, false), (1, false)]] }

/-- `tiny.cnf` with its last clause replaced by a copy of the first
    (satisfiable: atoms 0 and 1 true). -/
def fakeN16 : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)], .ofLiterals [(0, true), (1, true)]] }

lrat_reflect_cnf +rup fakeTerm (fakeN16) "LRATCatcher/Tests/tiny.cnf"
  "LRATCatcher/Tests/tiny.lrat"

/-- `tiny.cnf` without its last clause (satisfiable). -/
def fakeLenN16 : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)]] }

lrat_reflect_cnf +rup fakeLen (fakeLenN16) "LRATCatcher/Tests/tiny.cnf"
  "LRATCatcher/Tests/tiny.lrat"

section
local macro_rules | `(nat_lit 1) => `(nat_lit 0)
lrat_reflect +rup driftFile "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
end

lrat_reflect +rup ratFile "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/rat.lrat"

lrat_reflect_cnf +rup ratTerm (tinyN16) "LRATCatcher/Tests/tiny.cnf"
  "LRATCatcher/Tests/rat.lrat"

lrat_reflect +rup zeroFile "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat" 0

lrat_reflect_cnf +rup zeroTerm (tinyN16) "LRATCatcher/Tests/tiny.cnf"
  "LRATCatcher/Tests/tiny.lrat" 0

section
variable (hN16 : False)
include hN16
lrat_reflect_cnf +rup sectTerm (tinyN16) "LRATCatcher/Tests/tiny.cnf"
  "LRATCatcher/Tests/tiny.lrat"
end

section
local macro_rules
  | `(command| theorem $n:ident : $_:term := $_:term) =>
    `(command| theorem $n (_ : Unit) : True := True.intro)
lrat_reflect_cnf +rup macroTerm (tinyN16) "LRATCatcher/Tests/tiny.cnf"
  "LRATCatcher/Tests/tiny.lrat"
end

private def q16.tree : Nat := 7
lrat_reflect +rup q16 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

set_option debug.skipKernelTC true in
lrat_reflect_cnf +rup skipRup (fakeN16) "LRATCatcher/Tests/tiny.cnf"
  "LRATCatcher/Tests/tiny.lrat"

set_option debug.skipKernelTC true in
lrat_reflect_cnf +kernel skipKernel (fakeN16) "LRATCatcher/Tests/tiny.lrat"

-- `fakeList`: the clauses of `fakeN16` as a term `CNF.mk (List.map ofLiterals L).toArray`
-- (the kernel compares the table with `L`)
lrat_reflect_cnf +rup fakeList
  (Std.Sat.CNF.mk (List.map Std.Sat.CNF.Clause.ofLiterals
    [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
     [(0, true), (1, true)]]).toArray)
  "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

open Lean in
/-- The constants of the environment whose name has prefix `p`. -/
def withPrefix (env : Environment) (p : Name) : List Name :=
  env.constants.toList.filterMap fun (c, _) => if p.isPrefixOf c then some c else none

open Lean in
run_meta do
  let env ← getEnv
  let ctl := withPrefix env `ctlRup
  unless ctl.contains `ctlRup.inp && ctl.contains `ctlRup.ok2 do
    throwError "control: the search did not find the constants of ctlRup: {ctl}"
  for n in [`forgedFile, `dropFile, `dropTerm, `altFile, `fakeTerm, `fakeLen, `driftFile,
      `ratFile, `ratTerm, `zeroFile, `zeroTerm, `sectTerm, `macroTerm, `q16, `skipRup,
      `skipKernel, `fakeList] do
    let found := withPrefix env n
    unless found.isEmpty do throwError "constants remain for {n}: {found}"
  logInfo m!"N16_ABSENT_CHECKED (control found {ctl.length} constants of ctlRup)"

#eval IO.println "NEGTEST_MARKER_END"
