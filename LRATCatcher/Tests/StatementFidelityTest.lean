import LRATCatcher.Showcases.Schur
import LRATCatcher.Showcases.Ramsey
import LRATCatcher.Cover
import LRATCatcher.StreamImport
import LRATCatcher.Tests.TestSupport
import LRATCatcher.Tests.InitSupport

/-!
  Statement fidelity of the commands whose statement is determined by a file
  or by numbers (`elabTheoremChecked`). A syntax handler at the use site that
  rewrites a literal of the generated statement (`nat_lit 13`, a DIMACS
  string literal, a variable numeral of a kernel-mode CNF literal) would make
  the command state its theorem about another number or formula. Each case
  below asserts that the command fails with the error of
  `elabTheoremChecked` and that the theorem is not in the environment.

  In every case the certificate refutes the rewritten formula too, so the
  proof is accepted and only the statement check fails. The rewritten DIMACS
  strings of the cover case keep the formula and add a comment line: the
  check compares `Expr`s, not formulas.

  Positive controls: each handler changes a user-written term (an `example`
  that holds by `rfl` only with the handler active). Clean-context controls:
  the same commands succeed without the handlers. The handlers are `local`
  and end with their section.
-/

namespace LRATCatcher.Tests.StatementFidelityTest

open Lean Elab Command

-- `absent` and `#rejects`: LRATCatcher/Tests/TestSupport.lean

-- clean context: the commands succeed
lrat_reflect clean_reflect "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
lrat_reflect +kernel clean_kernel "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
lrat_decide clean_decide "LRATCatcher/Tests/var9.cnf"
lrat_decide +kernel clean_decide_k "LRATCatcher/Tests/var9.cnf"
lrat_cover_reflect clean_cover "examples/php43/base.cnf" "examples/php43/cubes.icnf"
  "examples/php43/leaf" "examples/php43/cover.lrat"
lrat_stream clean_stream "LRATCatcher/Tests/var9.cnf"
schur_lrat clean_numerals1 3 14 "examples/schur/schur_3_14.lrat"
ramsey_lrat clean_numerals2 6 3 3 "examples/ramsey/r33_6.lrat"

-- clean context, kernel mode at the representation switch of `arrayExpr`
-- (`Array.mkArrayN` for at most 8 elements, else `List.toArray`, as core's
-- `Quote` instance): 1, 7, 8, 9 and 17 clauses, a clause of 8 and of 9
-- literals (clauses are lists, no switch). A mismatch would reject a
-- legitimate import (with the bound mutated to 7, `boundary8` is rejected).
-- No case with 0 clauses: the empty CNF is satisfiable.
lrat_reflect +kernel boundary1 "LRATCatcher/Tests/boundary/empty1.cnf"
  "LRATCatcher/Tests/boundary/empty1.lrat"
lrat_reflect +kernel boundary7 "LRATCatcher/Tests/boundary/chain7.cnf"
  "LRATCatcher/Tests/boundary/chain7.lrat"
lrat_reflect +kernel boundary8 "LRATCatcher/Tests/boundary/chain8.cnf"
  "LRATCatcher/Tests/boundary/chain8.lrat"
lrat_reflect +kernel boundary9 "LRATCatcher/Tests/boundary/chain9.cnf"
  "LRATCatcher/Tests/boundary/chain9.lrat"
lrat_reflect +kernel boundary17 "LRATCatcher/Tests/boundary/chain17.cnf"
  "LRATCatcher/Tests/boundary/chain17.lrat"
lrat_reflect +kernel boundaryWide8 "LRATCatcher/Tests/boundary/wide8.cnf"
  "LRATCatcher/Tests/boundary/wide8.lrat"
lrat_reflect +kernel boundaryWide9 "LRATCatcher/Tests/boundary/wide9.cnf"
  "LRATCatcher/Tests/boundary/wide9.lrat"

-- positive control for `absent`
/-- error: LRATCatcher.Tests.StatementFidelityTest.clean_numerals1 is in the environment -/
#guard_msgs in
run_cmd absent `clean_numerals1

section Numerals1
local macro_rules | `(nat_lit 13) => `(nat_lit 14)
example : @OfNat.ofNat Nat (nat_lit 13) (instOfNatNat (nat_lit 13)) = 14 := rfl
/--
error: schur_lrat: the elaborated statement of 'numeralDrift1' differs from the one the command intended (a syntax handler, instance or notation in scope changed it); the theorem was not added
-/
#guard_msgs (error, drop all) in
schur_lrat numeralDrift1 3 13 "examples/schur/schur_3_14.lrat"
run_cmd absent `numeralDrift1
end Numerals1

section Numerals2
local macro_rules | `(nat_lit 5) => `(nat_lit 6)
example : @OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)) = 6 := rfl
/--
error: ramsey_lrat: the elaborated statement of 'numeralDrift2' differs from the one the command intended (a syntax handler, instance or notation in scope changed it); the theorem was not added
-/
#guard_msgs (error, drop all) in
ramsey_lrat numeralDrift2 5 3 3 "examples/ramsey/r33_6.lrat"
run_cmd absent `numeralDrift2
end Numerals2

-- drift.cnf is satisfiable, (x₀) ∧ (¬x₁); variable 1 read as 0 gives
-- (x₀) ∧ (¬x₀), which drift.lrat refutes
section Kernel
local macro_rules | `(nat_lit 1) => `(nat_lit 0)
example : @OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)) = 0 := rfl
/--
error: lrat_reflect: the elaborated statement of 'kernelDrift' differs from the one the command intended (a syntax handler, instance or notation in scope changed it); the theorem was not added
-/
#guard_msgs (error, drop all) in
lrat_reflect +kernel kernelDrift "LRATCatcher/Tests/drift.cnf" "LRATCatcher/Tests/drift.lrat"
run_cmd absent `kernelDrift
end Kernel

section DecideKernel
local macro_rules | `(nat_lit 8) => `(nat_lit 0)
example : @OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)) = 0 := rfl
/--
error: lrat_decide: the elaborated statement of 'decideKernelDrift' differs from the one the command intended (a syntax handler, instance or notation in scope changed it); the theorem was not added
-/
#guard_msgs (error, drop all) in
lrat_decide +kernel decideKernelDrift "LRATCatcher/Tests/var9.cnf"
run_cmd absent `decideKernelDrift
end DecideKernel

section String
local macro_rules | `("p cnf 2 2\n1 0\n-2 0\n") => `("p cnf 1 2\n1 0\n-1 0\n")
example : "p cnf 2 2\n1 0\n-2 0\n" = "p cnf 1 2\n1 0\n-1 0\n" := rfl
/--
error: lrat_reflect: the elaborated statement of 'stringDrift' differs from the one the command intended (a syntax handler, instance or notation in scope changed it); the theorem was not added
-/
#guard_msgs (error, drop all) in
lrat_reflect stringDrift "LRATCatcher/Tests/drift.cnf" "LRATCatcher/Tests/drift.lrat"
run_cmd absent `stringDrift
end String

-- var9.cnf, (x₈) ∧ (¬x₈), read as (x₀) ∧ (¬x₀): the solver's certificate
-- for the file refutes both
section DecideString
local macro_rules
  | `("c variable 9 only (index 8): no number of the certificate is 8\np cnf 9 2\n9 0\n-9 0\n") =>
    `("p cnf 1 2\n1 0\n-1 0\n")
example : "c variable 9 only (index 8): no number of the certificate is 8\np cnf 9 2\n9 0\n-9 0\n" =
    "p cnf 1 2\n1 0\n-1 0\n" := rfl
/--
error: lrat_decide: the elaborated statement of 'decideDrift' differs from the one the command intended (a syntax handler, instance or notation in scope changed it); the theorem was not added
-/
#guard_msgs (error, drop all) in
lrat_decide decideDrift "LRATCatcher/Tests/var9.cnf"
run_cmd absent `decideDrift
/--
error: lrat_stream: the elaborated statement of 'streamDrift' differs from the one the command intended (a syntax handler, instance or notation in scope changed it); the theorem was not added
-/
#guard_msgs (error, drop all) in
lrat_stream streamDrift "LRATCatcher/Tests/var9.cnf"
run_cmd absent `streamDrift
end DecideString

section Cover
local macro_rules
  | `("p cnf 12 22\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n") =>
    `("c comment\np cnf 12 22\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n")
example : "p cnf 12 22\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n" =
    "c comment\np cnf 12 22\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n" := rfl
/--
error: lrat_cover_reflect: the elaborated statement of 'coverDrift' differs from the one the command intended (a syntax handler, instance or notation in scope changed it); the theorem was not added
-/
#guard_msgs (error, drop all) in
lrat_cover_reflect coverDrift "examples/php43/base.cnf" "examples/php43/cubes.icnf"
  "examples/php43/leaf" "examples/php43/cover.lrat"
run_cmd absent `coverDrift
end Cover

/-! ## Generated modules: the base formula (`lrat_dimacs_def`)

The generators define a base formula given as a DIMACS file by
`lrat_dimacs_def base "text"` in the generated Base module, which is
elaborated with the user's `--import` modules. A string-literal handler
there changes a `def` written out silently (the theorem then states
`base.Unsat` for the changed formula); `lrat_dimacs_def` fails instead. -/

-- clean context
lrat_dimacs_def cleanBase "p cnf 2 2\n1 0\n-2 0\n"
example : cleanBase = LRATCatcher.parseDimacs "p cnf 2 2\n1 0\n-2 0\n" := rfl

section Generated
local macro_rules | `("p cnf 2 2\n1 0\n-2 0\n") => `("p cnf 1 2\n1 0\n-1 0\n")
-- a `def` written out: changed silently, and drift.lrat refutes the changed
-- formula (not covered by any check; the reader must inspect `defBase`)
def defBase : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "p cnf 2 2\n1 0\n-2 0\n"
lrat_reflect_cnf changedBase (defBase) "LRATCatcher/Tests/drift.lrat"
run_cmd do
  let some (.defnInfo v) := (← getEnv).find? ``defBase | throwError "no defBase"
  unless v.value == mkApp (mkConst ``LRATCatcher.parseDimacs) (mkStrLit "p cnf 1 2\n1 0\n-1 0\n") do
    throwError "defBase is not the changed formula"
-- `lrat_dimacs_def`: rejected
/--
error: lrat_dimacs_def: 'genBase' was not defined as `LRATCatcher.parseDimacs` of the given text (a syntax handler in scope changed the definition); the definition was not added
-/
#guard_msgs (error, drop all) in
lrat_dimacs_def genBase "p cnf 2 2\n1 0\n-2 0\n"
run_cmd absent `genBase
end Generated

/-! A handler on the inner `def` that keeps the value but changes the
compiled code: with `@[implemented_by otherCnf]`, native evaluation of a
proposition about the base would run `otherCnf` (an unsatisfiable formula)
instead. `lrat_dimacs_def` rejects it, an `unsafe` definition and a second
declaration as well. Positive control: the same handler gives a `def`
written out the attribute. -/

def otherCnf : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "p cnf 1 2\n1 0\n-1 0\n"

section Attrs
local macro_rules
  | `(command| def $n:ident : Std.Sat.CNF Nat := LRATCatcher.parseDimacs $s:str) =>
    `(command| @[implemented_by otherCnf] def $n : Std.Sat.CNF Nat := LRATCatcher.parseDimacs $s)
def attrCtl : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "p cnf 1 1\n1 0\n"
run_cmd do
  unless Compiler.getImplementedBy? (← getEnv) ``attrCtl == some ``otherCnf do
    throwError "control: attrCtl has no implemented_by"
/--
error: lrat_dimacs_def: the definition of 'attrBase' is not an ordinary definition: @[implemented_by LRATCatcher.Tests.StatementFidelityTest.otherCnf] (a syntax handler in scope changed the command; native evaluation would not run the definition); the definition was not added
-/
#guard_msgs (error, drop all) in
lrat_dimacs_def attrBase "p cnf 1 1\n1 0\n"
run_cmd absent `attrBase
end Attrs

section Unsafe
local macro_rules
  | `(command| def $n:ident : Std.Sat.CNF Nat := LRATCatcher.parseDimacs $s:str) =>
    `(command| unsafe def $n : Std.Sat.CNF Nat := LRATCatcher.parseDimacs $s)
/--
error: lrat_dimacs_def: the definition of 'unsafeBase' is not an ordinary definition: it is not a safe definition (a syntax handler in scope changed the command; native evaluation would not run the definition); the definition was not added
-/
#guard_msgs (error, drop all) in
lrat_dimacs_def unsafeBase "p cnf 1 1\n1 0\n"
run_cmd absent `unsafeBase
end Unsafe

/-! Two more ways to make compiled code run other code for a constant than
its definition: an `@[init f]` attribute (in a module that imports the
definition, its compiled value is the result of the initializer `f`) and a
constant `n._unsafe_rec`, which the code generator compiles in place of `n`
(`Lean.Compiler.LCNF.getDeclInfo?`), declared before the command or added by
a handler during it. `lrat_dimacs_def` rejects all three. Positive controls:
`initCtl` (`Tests/InitSupport.lean`) and `recCtl2` evaluate to two clauses,
their definitions to one. The positive control for a pre-declared constant
(`recCtl`) is in `Tests/Negative/N15.lean`: C output (`lean -c`, run by
`lake build`) of a module that declares both `n._unsafe_rec` and `n` panics
on Lean v4.36.0. -/

#guard (LRATCatcher.parseDimacs "p cnf 1 1\n1 0\n").clauses.size == 1
example : InitSupport.initCtl = LRATCatcher.parseDimacs "p cnf 1 1\n1 0\n" := rfl
#guard InitSupport.initCtl.clauses.size == 2
-- the attribute of the imported definition is seen
run_cmd do
  unless codeReplacements (← getEnv) ``InitSupport.initCtl ==
      ["@[init LRATCatcher.Tests.InitSupport.wrongInit]"] do
    throwError "init attribute of initCtl not seen"

section InitRec
local macro_rules
  | `(command| def $n:ident : Std.Sat.CNF Nat := LRATCatcher.parseDimacs $s:str) =>
    `(command| @[init InitSupport.wrongInit] def $n : Std.Sat.CNF Nat := (LRATCatcher.parseDimacs $s))
#rejects initBase "not an ordinary definition: @[init LRATCatcher.Tests.InitSupport.wrongInit]" in
  lrat_dimacs_def initBase "p cnf 1 1\n1 0\n"
end InitRec

def recBase._unsafe_rec : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "p cnf 1 2\n1 0\n-1 0\n"
#rejects recBase "not an ordinary definition: the constant LRATCatcher.Tests.StatementFidelityTest.recBase._unsafe_rec (compiled in its place)" in
  lrat_dimacs_def recBase "p cnf 1 1\n1 0\n"

/-- Adds `n._unsafe_rec := parseDimacs` of an unsatisfiable formula. -/
def addUnsafeRec (n : Name) : CoreM Unit :=
  addDecl (.defnDecl {
    name := Compiler.mkUnsafeRecName n
    levelParams := []
    type := mkApp (mkConst ``Std.Sat.CNF [.zero]) (mkConst ``Nat)
    value := mkApp (mkConst ``LRATCatcher.parseDimacs) (mkStrLit "p cnf 1 2\n1 0\n-1 0\n")
    hints := .abbrev
    safety := .safe })

section RecHandler
local elab_rules : command
  | `(command| def $n:ident : Std.Sat.CNF Nat := LRATCatcher.parseDimacs $s:str) => do
    let full := (← getCurrNamespace) ++ n.getId
    liftCoreM <| addUnsafeRec full
    elabCommand (← `(command| @[noinline] def $n : Std.Sat.CNF Nat := (LRATCatcher.parseDimacs $s)))
def recCtl2 : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "p cnf 1 1\n1 0\n"
#guard recCtl2.clauses.size == 2
#rejects recBase2 "the constant LRATCatcher.Tests.StatementFidelityTest.recBase2._unsafe_rec (compiled in its place)" in
  lrat_dimacs_def recBase2 "p cnf 1 1\n1 0\n"
run_cmd absent `recBase2._unsafe_rec
end RecHandler

/-! ## Proof integrity (`elabTheoremGuarded`)

Every command checks the axioms of the theorem it added: no `sorryAx`; the
standard axioms and its own native-evaluation axioms only (none in kernel
mode), plus the axioms of the constants of a user-given statement. Below,
the option `debug.proofAsSorry` (with `set_option … in` and as a section
option) and syntax handlers that rewrite the `native_decide` or
`decide +kernel` tactic to `sorry`, to `exact sorry`, or (kernel mode) to
`native_decide` make each command fail with the axiom error, and the theorem
is not added. Cases with a declared axiom are in `Tests/Negative/N14.lean`
(not part of a build target). -/

/-- Fails unless the theorem `n` of the current namespace depends on `sorryAx`
    (positive control for the tactic handlers). -/
def hasSorry (n : Name) : CommandElabM Unit := do
  let axs ← collectAxioms ((← getCurrNamespace) ++ n)
  unless axs.contains ``sorryAx do throwError "{n}: no sorryAx in {axs}"

/-- The CNF of `tiny.cnf` as a literal term (kernel-reducible). -/
def tinyDef : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)], .ofLiterals [(0, false), (1, false)]] }

-- clean context: the `_cnf` commands with `tinyDef`
lrat_reflect_cnf clean_reflect_cnf (tinyDef) "LRATCatcher/Tests/tiny.lrat"
lrat_reflect_cnf +kernel clean_reflect_cnf_k (tinyDef) "LRATCatcher/Tests/tiny.lrat"
lrat_stream_cnf clean_stream_cnf (tinyDef) "LRATCatcher/Tests/tiny.lrat"
lrat_stream_cnf_compact clean_stream_cnf_c (tinyDef) "LRATCatcher/Tests/tiny.lrat" 1

-- `lrat_dimacs_def` (see section `Attrs`): a handler that adds a second
-- declaration (the parentheses keep the value and stop the handler from
-- matching its own output)
section Extra
local macro_rules
  | `(command| def $n:ident : Std.Sat.CNF Nat := LRATCatcher.parseDimacs $s:str) => do
    return mkNullNode #[← `(command| def $n : Std.Sat.CNF Nat := (LRATCatcher.parseDimacs $s)),
      ← `(command| def extraDecl : Nat := 1)]
#rejects extraBase "the command added the declarations" in
  lrat_dimacs_def extraBase "p cnf 1 1\n1 0\n"
end Extra

-- positive control for `#rejects`: a command that succeeds is reported
/-- error: #rejects: no error contains 'x'; errors: [] -/
#guard_msgs in
#rejects ctlRejects "x" in
  lrat_reflect ctlRejects "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

-- rollback of the scopes: an option set by a rejected command does not
-- persist (the elaborated syntax sets it without `in`)
elab "rollback_probe" : command => do
  let n := mkIdent `rollbackTemp
  let a ← `(command| set_option debug.proofAsSorry true)
  let b ← `(command| theorem $n : True := True.intro)
  elabTheoremChecked "rollback_probe" n (mkConst ``False) (mkNullNode #[a, b])
#rejects rollbackTemp "rollback_probe: the elaborated statement of 'rollbackTemp' differs" in
  rollback_probe
run_cmd do
  if (← getOptions).getBool `debug.proofAsSorry false then
    throwError "the option set by the rejected command persists"

-- rollback of the cached `maxRecDepth` of the command state
run_cmd do
  let s ← get
  elabCommand (← `(command| set_option maxRecDepth 1234))
  unless (← get).maxRecDepth == 1234 do throwError "control: maxRecDepth not cached"
  restoreCommandState s
  unless (← get).maxRecDepth == s.maxRecDepth do throwError "control: not restored"
run_cmd do
  let old := (← get).maxRecDepth
  let n := mkIdent `rollbackDepth
  let a ← `(command| set_option maxRecDepth 1234)
  let b ← `(command| theorem $n : True := True.intro)
  try elabTheoremChecked "probe" n (mkConst ``False) (mkNullNode #[a, b]) catch _ => pure ()
  unless (← get).maxRecDepth == old do throwError "the cached maxRecDepth survived"
  absent `rollbackDepth

section SorryIn
#rejects sorryIn0 "lrat_reflect: the proof of 'sorryIn0' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_reflect sorryIn0 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects sorryIn1 "lrat_reflect: the proof of 'sorryIn1' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_reflect +kernel sorryIn1 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects sorryIn2 "lrat_reflect_cnf: the proof of 'sorryIn2' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_reflect_cnf sorryIn2 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects sorryIn3 "lrat_reflect_cnf: the proof of 'sorryIn3' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_reflect_cnf +kernel sorryIn3 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects sorryIn4 "lrat_decide: the proof of 'sorryIn4' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_decide sorryIn4 "LRATCatcher/Tests/var9.cnf"
#rejects sorryIn5 "lrat_decide: the proof of 'sorryIn5' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_decide +kernel sorryIn5 "LRATCatcher/Tests/var9.cnf"
#rejects sorryIn6 "lrat_cover_reflect: the proof of 'sorryIn6' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_cover_reflect sorryIn6 "examples/php43/base.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects sorryIn7 "lrat_cover_reflect_cnf: the proof of 'sorryIn7' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_cover_reflect_cnf sorryIn7 (LRATCatcher.Ramsey.encode 6 3 3)
    "examples/ramsey/r33cc/cubes.icnf" "examples/ramsey/r33cc/leaf" "examples/ramsey/r33cc/cover.lrat"
#rejects sorryIn8 "lrat_stream: the proof of 'sorryIn8' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_stream sorryIn8 "LRATCatcher/Tests/var9.cnf"
#rejects sorryIn9 "lrat_stream_cnf: the proof of 'sorryIn9' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_stream_cnf sorryIn9 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects sorryIn10 "lrat_stream_cnf_compact: the proof of 'sorryIn10' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  lrat_stream_cnf_compact sorryIn10 (tinyDef) "LRATCatcher/Tests/tiny.lrat" 1
#rejects sorryIn11 "schur_lrat: the proof of 'sorryIn11' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  schur_lrat sorryIn11 3 14 "examples/schur/schur_3_14.lrat"
#rejects sorryIn12 "ramsey_lrat: the proof of 'sorryIn12' depends on the axiom(s) [sorryAx]" in
  set_option debug.proofAsSorry true in
  ramsey_lrat sorryIn12 6 3 3 "examples/ramsey/r33_6.lrat"
end SorryIn

section SorryOption
set_option debug.proofAsSorry true
#rejects sorryOpt0 "lrat_reflect: the proof of 'sorryOpt0' depends on the axiom(s) [sorryAx]" in
  lrat_reflect sorryOpt0 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects sorryOpt1 "lrat_reflect: the proof of 'sorryOpt1' depends on the axiom(s) [sorryAx]" in
  lrat_reflect +kernel sorryOpt1 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects sorryOpt2 "lrat_reflect_cnf: the proof of 'sorryOpt2' depends on the axiom(s) [sorryAx]" in
  lrat_reflect_cnf sorryOpt2 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects sorryOpt3 "lrat_reflect_cnf: the proof of 'sorryOpt3' depends on the axiom(s) [sorryAx]" in
  lrat_reflect_cnf +kernel sorryOpt3 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects sorryOpt4 "lrat_decide: the proof of 'sorryOpt4' depends on the axiom(s) [sorryAx]" in
  lrat_decide sorryOpt4 "LRATCatcher/Tests/var9.cnf"
#rejects sorryOpt5 "lrat_decide: the proof of 'sorryOpt5' depends on the axiom(s) [sorryAx]" in
  lrat_decide +kernel sorryOpt5 "LRATCatcher/Tests/var9.cnf"
#rejects sorryOpt6 "lrat_cover_reflect: the proof of 'sorryOpt6' depends on the axiom(s) [sorryAx]" in
  lrat_cover_reflect sorryOpt6 "examples/php43/base.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects sorryOpt7 "lrat_cover_reflect_cnf: the proof of 'sorryOpt7' depends on the axiom(s) [sorryAx]" in
  lrat_cover_reflect_cnf sorryOpt7 (LRATCatcher.Ramsey.encode 6 3 3)
    "examples/ramsey/r33cc/cubes.icnf" "examples/ramsey/r33cc/leaf" "examples/ramsey/r33cc/cover.lrat"
#rejects sorryOpt8 "lrat_stream: the proof of 'sorryOpt8' depends on the axiom(s) [sorryAx]" in
  lrat_stream sorryOpt8 "LRATCatcher/Tests/var9.cnf"
#rejects sorryOpt9 "lrat_stream_cnf: the proof of 'sorryOpt9' depends on the axiom(s) [sorryAx]" in
  lrat_stream_cnf sorryOpt9 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects sorryOpt10 "lrat_stream_cnf_compact: the proof of 'sorryOpt10' depends on the axiom(s) [sorryAx]" in
  lrat_stream_cnf_compact sorryOpt10 (tinyDef) "LRATCatcher/Tests/tiny.lrat" 1
#rejects sorryOpt11 "schur_lrat: the proof of 'sorryOpt11' depends on the axiom(s) [sorryAx]" in
  schur_lrat sorryOpt11 3 14 "examples/schur/schur_3_14.lrat"
#rejects sorryOpt12 "ramsey_lrat: the proof of 'sorryOpt12' depends on the axiom(s) [sorryAx]" in
  ramsey_lrat sorryOpt12 6 3 3 "examples/ramsey/r33_6.lrat"
end SorryOption

section TacticSorry
local macro_rules | `(tactic| native_decide) => `(tactic| sorry)
local macro_rules | `(tactic| decide +kernel) => `(tactic| sorry)
theorem ctlSorry : (1 : Nat) = 2 := by native_decide
theorem ctlSorryK : (1 : Nat) = 2 := by decide +kernel
run_cmd hasSorry `ctlSorry; hasSorry `ctlSorryK
#rejects tacSorry0 "lrat_reflect: the proof of 'tacSorry0' depends on the axiom(s) [sorryAx]" in
  lrat_reflect tacSorry0 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects tacSorry1 "lrat_reflect: the proof of 'tacSorry1' depends on the axiom(s) [sorryAx]" in
  lrat_reflect +kernel tacSorry1 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects tacSorry2 "lrat_reflect_cnf: the proof of 'tacSorry2' depends on the axiom(s) [sorryAx]" in
  lrat_reflect_cnf tacSorry2 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects tacSorry3 "lrat_reflect_cnf: the proof of 'tacSorry3' depends on the axiom(s) [sorryAx]" in
  lrat_reflect_cnf +kernel tacSorry3 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects tacSorry4 "lrat_decide: the proof of 'tacSorry4' depends on the axiom(s) [sorryAx]" in
  lrat_decide tacSorry4 "LRATCatcher/Tests/var9.cnf"
#rejects tacSorry5 "lrat_decide: the proof of 'tacSorry5' depends on the axiom(s) [sorryAx]" in
  lrat_decide +kernel tacSorry5 "LRATCatcher/Tests/var9.cnf"
#rejects tacSorry6 "lrat_cover_reflect: the proof of 'tacSorry6' depends on the axiom(s) [sorryAx]" in
  lrat_cover_reflect tacSorry6 "examples/php43/base.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects tacSorry7 "lrat_cover_reflect_cnf: the proof of 'tacSorry7' depends on the axiom(s) [sorryAx]" in
  lrat_cover_reflect_cnf tacSorry7 (LRATCatcher.Ramsey.encode 6 3 3)
    "examples/ramsey/r33cc/cubes.icnf" "examples/ramsey/r33cc/leaf" "examples/ramsey/r33cc/cover.lrat"
#rejects tacSorry8 "lrat_stream: the proof of 'tacSorry8' depends on the axiom(s) [sorryAx]" in
  lrat_stream tacSorry8 "LRATCatcher/Tests/var9.cnf"
#rejects tacSorry9 "lrat_stream_cnf: the proof of 'tacSorry9' depends on the axiom(s) [sorryAx]" in
  lrat_stream_cnf tacSorry9 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects tacSorry10 "lrat_stream_cnf_compact: the proof of 'tacSorry10' depends on the axiom(s) [sorryAx]" in
  lrat_stream_cnf_compact tacSorry10 (tinyDef) "LRATCatcher/Tests/tiny.lrat" 1
#rejects tacSorry11 "schur_lrat: the proof of 'tacSorry11' depends on the axiom(s) [sorryAx]" in
  schur_lrat tacSorry11 3 14 "examples/schur/schur_3_14.lrat"
#rejects tacSorry12 "ramsey_lrat: the proof of 'tacSorry12' depends on the axiom(s) [sorryAx]" in
  ramsey_lrat tacSorry12 6 3 3 "examples/ramsey/r33_6.lrat"
end TacticSorry

section TacticExactSorry
local macro_rules | `(tactic| native_decide) => `(tactic| exact sorry)
local macro_rules | `(tactic| decide +kernel) => `(tactic| exact sorry)
theorem ctlExactSorry : (1 : Nat) = 2 := by native_decide
theorem ctlExactSorryK : (1 : Nat) = 2 := by decide +kernel
run_cmd hasSorry `ctlExactSorry; hasSorry `ctlExactSorryK
#rejects tacExactSorry0 "lrat_reflect: the proof of 'tacExactSorry0' depends on the axiom(s) [sorryAx]" in
  lrat_reflect tacExactSorry0 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects tacExactSorry1 "lrat_reflect: the proof of 'tacExactSorry1' depends on the axiom(s) [sorryAx]" in
  lrat_reflect +kernel tacExactSorry1 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects tacExactSorry2 "lrat_reflect_cnf: the proof of 'tacExactSorry2' depends on the axiom(s) [sorryAx]" in
  lrat_reflect_cnf tacExactSorry2 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects tacExactSorry3 "lrat_reflect_cnf: the proof of 'tacExactSorry3' depends on the axiom(s) [sorryAx]" in
  lrat_reflect_cnf +kernel tacExactSorry3 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects tacExactSorry4 "lrat_decide: the proof of 'tacExactSorry4' depends on the axiom(s) [sorryAx]" in
  lrat_decide tacExactSorry4 "LRATCatcher/Tests/var9.cnf"
#rejects tacExactSorry5 "lrat_decide: the proof of 'tacExactSorry5' depends on the axiom(s) [sorryAx]" in
  lrat_decide +kernel tacExactSorry5 "LRATCatcher/Tests/var9.cnf"
#rejects tacExactSorry6 "lrat_cover_reflect: the proof of 'tacExactSorry6' depends on the axiom(s) [sorryAx]" in
  lrat_cover_reflect tacExactSorry6 "examples/php43/base.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat"
#rejects tacExactSorry7 "lrat_cover_reflect_cnf: the proof of 'tacExactSorry7' depends on the axiom(s) [sorryAx]" in
  lrat_cover_reflect_cnf tacExactSorry7 (LRATCatcher.Ramsey.encode 6 3 3)
    "examples/ramsey/r33cc/cubes.icnf" "examples/ramsey/r33cc/leaf" "examples/ramsey/r33cc/cover.lrat"
#rejects tacExactSorry8 "lrat_stream: the proof of 'tacExactSorry8' depends on the axiom(s) [sorryAx]" in
  lrat_stream tacExactSorry8 "LRATCatcher/Tests/var9.cnf"
#rejects tacExactSorry9 "lrat_stream_cnf: the proof of 'tacExactSorry9' depends on the axiom(s) [sorryAx]" in
  lrat_stream_cnf tacExactSorry9 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects tacExactSorry10 "lrat_stream_cnf_compact: the proof of 'tacExactSorry10' depends on the axiom(s) [sorryAx]" in
  lrat_stream_cnf_compact tacExactSorry10 (tinyDef) "LRATCatcher/Tests/tiny.lrat" 1
#rejects tacExactSorry11 "schur_lrat: the proof of 'tacExactSorry11' depends on the axiom(s) [sorryAx]" in
  schur_lrat tacExactSorry11 3 14 "examples/schur/schur_3_14.lrat"
#rejects tacExactSorry12 "ramsey_lrat: the proof of 'tacExactSorry12' depends on the axiom(s) [sorryAx]" in
  ramsey_lrat tacExactSorry12 6 3 3 "examples/ramsey/r33_6.lrat"
end TacticExactSorry

section KernelNative
local macro_rules | `(tactic| decide +kernel) => `(tactic| native_decide)
#rejects kernelNative1 "lrat_reflect: the proof of 'kernelNative1' depends on the axiom(s) [LRATCatcher.Tests.StatementFidelityTest.kernelNative1._native.native_decide.ax_1_1]" in
  lrat_reflect +kernel kernelNative1 "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
#rejects kernelNative3 "lrat_reflect_cnf: the proof of 'kernelNative3' depends on the axiom(s) [LRATCatcher.Tests.StatementFidelityTest.kernelNative3._native.native_decide.ax_1_1]" in
  lrat_reflect_cnf +kernel kernelNative3 (tinyDef) "LRATCatcher/Tests/tiny.lrat"
#rejects kernelNative5 "lrat_decide: the proof of 'kernelNative5' depends on the axiom(s) [LRATCatcher.Tests.StatementFidelityTest.kernelNative5._native.native_decide.ax_1_1]" in
  lrat_decide +kernel kernelNative5 "LRATCatcher/Tests/var9.cnf"
end KernelNative

/-! ## Commands invoked from a user macro (hygiene)

A theorem name written inside a macro carries macro scopes, which
`Name.append` moves to the end: the native-evaluation axiom of
`hygR._@.….hyg.3` is `hygR._native.native_decide.ax_1_1._@.….hyg.3`. The
axiom check separates the scopes (`isNativeAxiomOf`). Each command family
below is invoked once from a macro; the theorem is added and its type is the
type of the direct invocation above. -/

/-- The type of the theorem of this module whose name without macro scopes is
    `n` in the current namespace (there must be exactly one constant with
    macro scopes of that name). -/
def hygType (n : Name) : CommandElabM Expr := do
  let full := (← getCurrNamespace) ++ n
  let env := (← getEnv).checked.get
  let found := env.constants.map₂.foldl (init := []) fun acc c i =>
    if c.hasMacroScopes && c.eraseMacroScopes == full then i :: acc else acc
  match found with
  | [.thmInfo v] => return v.type
  | l => throwError "{l.length} constants with macro scopes named {full}"

/-- The theorem `hyg` (added from a macro) has the type of the theorem
    `direct` of the current namespace. -/
def sameAsDirect (hyg direct : Name) : CommandElabM Unit := do
  let t ← hygType hyg
  let some (.thmInfo v) := (← getEnv).find? ((← getCurrNamespace) ++ direct)
    | throwError "no theorem {direct}"
  unless t == v.type do throwError "{hyg}: type differs from {direct}"

macro "via_reflect" : command =>
  `(command| lrat_reflect hygR "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat")
macro "via_decide" : command => `(command| lrat_decide hygD "LRATCatcher/Tests/var9.cnf")
macro "via_kernel" : command =>
  `(command| lrat_reflect +kernel hygK "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat")
macro "via_cover" : command =>
  `(command| lrat_cover_reflect hygC "examples/php43/base.cnf" "examples/php43/cubes.icnf"
    "examples/php43/leaf" "examples/php43/cover.lrat")
macro "via_stream_cnf" : command =>
  `(command| lrat_stream_cnf hygS (tinyDef) "LRATCatcher/Tests/tiny.lrat")
macro "via_schur" : command => `(command| schur_lrat hygSchur 3 14 "examples/schur/schur_3_14.lrat")
via_reflect
via_decide
via_kernel
via_cover
via_stream_cnf
via_schur
run_cmd do
  sameAsDirect `hygR `clean_reflect
  sameAsDirect `hygD `clean_decide
  sameAsDirect `hygK `clean_kernel
  sameAsDirect `hygC `clean_cover
  sameAsDirect `hygS `clean_stream_cnf
  sameAsDirect `hygSchur `clean_numerals1

-- positive control for `hygType`: a name without macro scopes is not found
/-- error: 0 constants with macro scopes named LRATCatcher.Tests.StatementFidelityTest.clean_reflect -/
#guard_msgs in
run_cmd discard <| hygType `clean_reflect

-- the axiom check still applies from a macro: a sorry proof is rejected
macro "via_reflect_sorry" : command =>
  `(command| set_option debug.proofAsSorry true in
    lrat_reflect hygSorry "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat")
#rejects hygSorry "depends on the axiom(s) [sorryAx]" in via_reflect_sorry
/-- error: 0 constants with macro scopes named LRATCatcher.Tests.StatementFidelityTest.hygSorry -/
#guard_msgs in
run_cmd discard <| hygType `hygSorry

-- ownership is componentwise and needs the same macro scopes
#guard isNativeAxiomOf `leaf1 `leaf1._native.native_decide.ax_1_1
#guard !isNativeAxiomOf `leaf1 `leaf10._native.native_decide.ax_1_1
#guard !isNativeAxiomOf `leaf10 `leaf1._native.native_decide.ax_1_1
run_cmd do
  let thm ← MonadQuotation.addMacroScope `hygOwner
  let ax := thm ++ `_native.native_decide.ax_1_1
  unless thm.hasMacroScopes && ax.hasMacroScopes do throwError "no macro scopes"
  unless isNativeAxiomOf thm ax do throwError "scoped axiom not owned"
  if isNativeAxiomOf thm.eraseMacroScopes ax then throwError "owned across scopes"
  if isNativeAxiomOf thm (`hygOwner._native.native_decide.ax_1_1) then
    throwError "unscoped axiom owned by a scoped theorem"
  let priv := mkPrivateName (← getEnv) `hygOwner
  unless isNativeAxiomOf `hygOwner (priv ++ `_native.native_decide.ax_1_1) do
    throwError "private axiom of a public theorem not owned"

/-! ## The final theorem of generated modules (`lrat_assert_unsat`)

The generators end `Main` with `lrat_assert_unsat base_unsat base`. Here
`tinyDef` plays the base and this module the generated module set (root
`LRATCatcher.Tests`). Accepted: theorems from `lrat_reflect_cnf` in native
and kernel mode. Rejected: a proof replaced by `sorry`, a statement about
another constant (definitionally equal), a definition instead of a theorem,
a user axiom, an axiom named as a native-evaluation axiom without an owner
theorem, and a base with `implemented_by` or `init` (a base with an
`_unsafe_rec` constant: `Tests/Negative/N15.lean`, for the reason given
above `section InitRec`). -/

lrat_assert_unsat clean_reflect_cnf tinyDef
lrat_assert_unsat clean_reflect_cnf_k tinyDef

set_option debug.proofAsSorry true in
theorem sorryFinal : tinyDef.Unsat := clean_reflect_cnf
#rejects assertSorry "the proof of 'LRATCatcher.Tests.StatementFidelityTest.sorryFinal' depends on the axiom(s) [sorryAx]" in
  lrat_assert_unsat sorryFinal tinyDef

def tinyDef2 : Std.Sat.CNF Nat := tinyDef
theorem otherFinal : tinyDef2.Unsat := clean_reflect_cnf
#rejects assertOther "lrat_assert_unsat: the statement of 'LRATCatcher.Tests.StatementFidelityTest.otherFinal' is" in
  lrat_assert_unsat otherFinal tinyDef
#rejects assertDef "is not a theorem" in
  lrat_assert_unsat tinyDef tinyDef

axiom userUnsat : tinyDef.Unsat
theorem axFinal : tinyDef.Unsat := userUnsat
#rejects assertAx "depends on the axiom(s) [LRATCatcher.Tests.StatementFidelityTest.userUnsat]" in
  lrat_assert_unsat axFinal tinyDef

axiom noOwner._native.native_decide.ax_1_1 : tinyDef.Unsat
theorem fakeNativeFinal : tinyDef.Unsat := noOwner._native.native_decide.ax_1_1
#rejects assertFakeNative "depends on the axiom(s) [LRATCatcher.Tests.StatementFidelityTest.noOwner._native.native_decide.ax_1_1]" in
  lrat_assert_unsat fakeNativeFinal tinyDef

@[implemented_by otherCnf] def implBase : Std.Sat.CNF Nat := tinyDef
theorem implFinal : implBase.Unsat := clean_reflect_cnf
#rejects assertImpl "carries [@[implemented_by LRATCatcher.Tests.StatementFidelityTest.otherCnf]]" in
  lrat_assert_unsat implFinal implBase

def tinyInit : IO (Std.Sat.CNF Nat) := pure tinyDef
@[init tinyInit] def initFinBase : Std.Sat.CNF Nat := tinyDef
theorem initFinal : initFinBase.Unsat := clean_reflect_cnf
#rejects assertInit "carries [@[init LRATCatcher.Tests.StatementFidelityTest.tinyInit]]" in
  lrat_assert_unsat initFinal initFinBase

/-! The owner of a native-evaluation axiom is read from the LAST `_native`
component of its name, followed by the tactic and `ax_<i>…`. A theorem in a
namespace `_native` passes both checks; with the first `_native` component
(positive control) its owner would be the enclosing namespace, which is not a
theorem. -/

namespace _native
lrat_reflect_cnf nsGenuine (tinyDef) "LRATCatcher/Tests/tiny.lrat"
lrat_assert_unsat nsGenuine tinyDef
end _native
run_cmd do
  let thm := ``_native.nsGenuine
  let axs := (← collectAxioms thm).toList.filter isNativeAxiom
  let [a] := axs | throwError "expected one native axiom, got {axs}"
  unless nativeAxiomOwner? a == some thm do throwError "owner of {a} not found"
  let cs := a.components
  let some i := cs.idxOf? `_native | throwError "no _native"
  let first := (cs.take i).foldl Name.appendCore .anonymous
  if (← getEnv).find? first matches some (.thmInfo _) then
    throwError "control: the first-`_native` owner {first} is a theorem"

-- name shapes
#guard nativeAxiomOwner? `a.b._native.native_decide.ax_1 == some `a.b
#guard nativeAxiomOwner? `a._native.b._native.bv_decide.ax_1_2 == some `a._native.b
#guard nativeAxiomOwner? `a._native.fake == none
#guard nativeAxiomOwner? `a._native.native_decide.ax == none
#guard nativeAxiomOwner? `a._native.native_decide.ax_1x == none
#guard nativeAxiomOwner? `_native.native_decide.ax_1 == none

/-! Axioms declared under a native-evaluation name: rejected unless name,
type (`e = true`) and use by the owner theorem all fit. The last case is
accepted: the check is a plausibility check, not provenance. -/

theorem spoofOwner : True := True.intro
axiom spoofOwner._native.fake : tinyDef.Unsat
theorem spoofFinal1 : tinyDef.Unsat := spoofOwner._native.fake
#rejects assertSpoof1 "depends on the axiom(s) [LRATCatcher.Tests.StatementFidelityTest.spoofOwner._native.fake]" in
  lrat_assert_unsat spoofFinal1 tinyDef

axiom spoofOwner._native.native_decide.ax_1_1 : tinyDef.Unsat
theorem spoofFinal2 : tinyDef.Unsat := spoofOwner._native.native_decide.ax_1_1
#rejects assertSpoof2 "depends on the axiom(s) [LRATCatcher.Tests.StatementFidelityTest.spoofOwner._native.native_decide.ax_1_1]" in
  lrat_assert_unsat spoofFinal2 tinyDef

axiom spoofOwner._native.native_decide.ax_2 : true = true
theorem spoofFinal3 : tinyDef.Unsat :=
  (fun (_ : true = true) => clean_reflect_cnf) spoofOwner._native.native_decide.ax_2
#rejects assertSpoof3 "depends on the axiom(s) [LRATCatcher.Tests.StatementFidelityTest.spoofOwner._native.native_decide.ax_2]" in
  lrat_assert_unsat spoofFinal3 tinyDef

axiom usedOwner._native.native_decide.ax_1 : true = true
theorem usedOwner : true = true := usedOwner._native.native_decide.ax_1
theorem spoofFinal4 : tinyDef.Unsat := (fun (_ : true = true) => clean_reflect_cnf) usedOwner
lrat_assert_unsat spoofFinal4 tinyDef


end LRATCatcher.Tests.StatementFidelityTest
