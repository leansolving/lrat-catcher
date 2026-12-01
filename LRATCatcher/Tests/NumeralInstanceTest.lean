import LRATCatcher.Showcases.Schur
import LRATCatcher.Showcases.Ramsey
import LRATCatcher.StreamImport

/-!
  Numerals that a command builds from its own syntax (`schur_lrat k n`,
  `ramsey_lrat n s t`, the variables of the CNF literal of `lrat_reflect
  +kernel` and `lrat_decide +kernel`, `k` of `lrat_stream_cnf_compact`) are
  elaborated without instance synthesis (`natLitTerm`), so a nonstandard
  `OfNat Nat` instance in scope at the use site cannot change the number in
  the statement. Each check compares the generated `Expr` with `mkNatLit` or
  with the same command run before the instance is in scope; the module fails
  to build if a check fails. Without `natLitTerm` each case below fails: the
  Schur and Ramsey checks would run on another formula than the certificate
  refutes, the kernel statement would mention `bad8`, the compacting check
  would get `k = 0`.

  Positive controls: with the same instances in scope, a numeral written by
  the user does change (`14 = 15` holds by `rfl`, and the `Expr` of a
  user-written statement differs from the expected one), and a command that
  takes a user term states the theorem about what that term elaborates to.

  The expected values are defined before the sections: a numeral inside a
  section with a nonstandard instance would itself be affected.
-/

namespace LRATCatcher.Tests.NumeralInstanceTest

open Lean Meta LRATCatcher LRATCatcher.Schur LRATCatcher.Ramsey

set_option Elab.async false

/-- The type of the constant `n` is `e`, and it does not mention `bad`. -/
def expectType (n : Name) (e : Expr) (bad : Name) : MetaM Unit := do
  let t := (← getConstInfo n).type
  unless t == e do throwError "{n}: type {t} is not the expected {e}"
  if t.getUsedConstants.contains bad then throwError "{n}: type mentions {bad}"

/-- `¬ hasKSchurFreeColoring 3 14` with standard numerals. -/
def schurType : Expr :=
  mkNot (mkApp2 (mkConst ``hasKSchurFreeColoring) (mkNatLit 3) (mkNatLit 14))

/-- `¬ hasRamseyFreeColoring 6 3 3` with standard numerals. -/
def ramseyType : Expr :=
  mkNot (mkApp3 (mkConst ``hasRamseyFreeColoring) (mkNatLit 6) (mkNatLit 3) (mkNatLit 3))

/-- The standard numeral `1`. -/
def one : Expr := mkNatLit 1

/-- The argument `k` of `streamAcceptsAtC_sound` in the proof of `n`. -/
def compactK (n : Name) : MetaM Expr := do
  let some (.thmInfo v) := (← getEnv).find? n | throwError "{n}: no theorem"
  unless v.value.isAppOfArity ``streamAcceptsAtC_sound 5 do
    throwError "{n}: proof is not an application of streamAcceptsAtC_sound"
  return v.value.getAppArgs[3]!

-- clean context: the kernel-mode statement for the comparison below
lrat_reflect +kernel var9_clean "LRATCatcher/Tests/var9.cnf" "LRATCatcher/Tests/var9.lrat"

def c1 : String := include_str "../../examples/php43/leaf1.cnf"

section Schur
/-- A nonstandard instance: the numeral `14` means 15. -/
local instance bad14 : OfNat Nat 14 := ⟨15⟩

-- positive control: the instance is active for user-written numerals
example : (14 : Nat) = 15 := rfl
run_meta do
  let t ← Elab.Term.TermElabM.run' <| Elab.Term.elabTerm
    (← `(¬ LRATCatcher.Schur.hasKSchurFreeColoring 3 14)) none
  let t ← instantiateMVars t
  if t == schurType then throwError "control: user term not affected"
  unless t.getUsedConstants.contains ``bad14 do throwError "control: bad14 not used"

schur_lrat schur3_upper 3 14 "examples/schur/schur_3_14.lrat"
run_meta expectType ``schur3_upper schurType ``bad14
end Schur

section Ramsey
/-- A nonstandard instance: the numeral `6` means 5. -/
local instance bad6 : OfNat Nat 6 := ⟨5⟩
example : (6 : Nat) = 5 := rfl
ramsey_lrat r33_upper 6 3 3 "examples/ramsey/r33_6.lrat"
run_meta expectType ``r33_upper ramseyType ``bad6
end Ramsey

section Kernel
/-- A nonstandard instance for the variable index 8 of var9.cnf. -/
local instance bad8 : OfNat Nat 8 := ⟨0⟩
example : (8 : Nat) = 0 := rfl
lrat_reflect +kernel var9_bad "LRATCatcher/Tests/var9.cnf" "LRATCatcher/Tests/var9.lrat"
run_meta expectType ``var9_bad (← getConstInfo ``var9_clean).type ``bad8
end Kernel

section Compact
/-- A nonstandard instance: the numeral `1` means 0 (no compaction). -/
local instance bad1 : OfNat Nat 1 := ⟨0⟩
example : (1 : Nat) = 0 := rfl
-- one block of the default size: accepted for every k
lrat_stream_cnf_compact leaf1_c (LRATCatcher.parseDimacs c1) "examples/php43/leaf1.lrat" 1
-- the statement has no `k`; the `k` given to the checker is the standard 1
run_meta do
  let k ← compactK ``leaf1_c
  unless k == one do throwError "leaf1_c: k is {k}, not the standard numeral 1"
end Compact

section UserTerm
/-- A nonstandard instance: the numeral `13` means 14. -/
local instance bad13 : OfNat Nat 13 := ⟨14⟩
-- by design: a user term is elaborated in the context of use, here
-- `encodeK 3 13` means `encodeK 3 14`, which the certificate refutes
lrat_reflect_cnf user_term (LRATCatcher.Schur.encodeK 3 13) "examples/schur/schur_3_14.lrat"
run_meta do
  let t := (← getConstInfo ``user_term).type
  unless t.getUsedConstants.contains ``bad13 do throwError "user_term: bad13 not used"
end UserTerm

end LRATCatcher.Tests.NumeralInstanceTest
