import LRATCatcher.StreamImport

/-! N6 (regression test; under the earlier design this derived `False` by
    writing checker state from outside): the earlier layer kept the last
    accepted run in a private `initialize`d reference, which a term elaborator
    building the private constant's name could write. Here the same term
    elaborator (`oldSlotRef`) names it in the stream module (unknown now), and
    `run_meta` looks for any constant of module `LRATCatcher.StreamImport`,
    private or public, that could hold state (an `opaque` constant, or one of
    type `IO.Ref _`) and fails if it finds one. The claim derived then,
    `streamAcceptsAt p (empty formula) 0 = true` by `native_decide`, is
    evaluated: with fuel 0 the check cannot accept, so exit 1, no marker.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

open Lean LRATCatcher Std.Sat

set_option Elab.async false

elab "oldSlotRef" : term =>
  pure (mkConst (mkPrivateNameCore `LRATCatcher.StreamImport `LRATCatcher.verifiedSlot))

run_cmd
  (oldSlotRef : IO.Ref (Option (CNF Nat × Nat × Option Nat))).set
    (some ((⟨#[]⟩ : CNF Nat), 0, none))

open Meta in
run_meta do
  let env ← getEnv
  let some mod := env.getModuleIdx? `LRATCatcher.StreamImport
    | throwError "module LRATCatcher.StreamImport not imported"
  let mut n : Nat := 0
  let mut nPriv : Nat := 0
  for (c, ci) in env.constants.toList do
    unless env.getModuleIdxFor? c == some mod do continue
    n := n + 1
    if isPrivateName c then nPriv := nPriv + 1
    if let .opaqueInfo _ := ci then
      throwError "state-holding candidate (opaque): {c}"
    if (← whnf ci.type).isAppOf ``ST.Ref then
      throwError "state-holding candidate (IO.Ref): {c}"
  logInfo m!"no opaque or IO.Ref constant among the {n} constants ({nPriv} private) of LRATCatcher.StreamImport"

theorem slotFalse : False := by
  have h : streamAcceptsAt "LRATCatcher/Tests/Negative/empty.lrat" (⟨#[]⟩ : CNF Nat) 0 = true := by
    native_decide
  simp [streamAcceptsAt, checkStreamCnf, checkStream] at h

#print axioms slotFalse

#eval IO.println "NEGTEST_MARKER_END"
