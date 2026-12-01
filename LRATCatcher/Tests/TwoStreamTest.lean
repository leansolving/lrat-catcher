import LRATCatcher.StreamImport

/-!
  TwoStreamTest — two streamed imports in one module. The two PHP(4,3)
  leaves (cubes `1` and `-1` of examples/php43/) are imported with
  `lrat_stream_cnf`, each reading its certificate from a regular file
  (examples/php43/leaf{1,2}.lrat, paths relative to the package root, so
  build with `lake build LRATCatcher.Tests.TwoStreamTest` or run
  `lake env lean` from the root; no environment variable, FIFO, or solver).
  The two theorems are composed into one. Each import adds exactly one
  native axiom, and its type is
  `decide (streamAcceptsAt path t streamFuel = true) = true` with `path` the
  string literal of its own certificate and `t` the formula of its own
  theorem (the argument of `CNF.Unsat` in the theorem's type, compared as an
  expression); the check below establishes this. It also follows the
  constants of each axiom type, and of the values of the definitions it
  reaches in the library modules (root `LRATCatcher`) and in this module,
  and fails on an opaque constant among them.
  Trust base of the composition: 3 standard axioms + one `native_decide`
  axiom per import (`#print axioms` below).
-/

namespace LRATCatcher.Tests.TwoStreamTest

/-- examples/php43/leaf1.cnf: the base formula plus the unit cube `1`. -/
def c1 : String := "p cnf 12 23\n1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

/-- examples/php43/leaf2.cnf: the base formula plus the unit cube `-1`. -/
def c2 : String := "p cnf 12 23\n-1 0\n1 2 3 0\n4 5 6 0\n7 8 9 0\n10 11 12 0\n-1 -4 0\n-1 -7 0\n-1 -10 0\n-4 -7 0\n-4 -10 0\n-7 -10 0\n-2 -5 0\n-2 -8 0\n-2 -11 0\n-5 -8 0\n-5 -11 0\n-8 -11 0\n-3 -6 0\n-3 -9 0\n-3 -12 0\n-6 -9 0\n-6 -12 0\n-9 -12 0\n"

lrat_stream_cnf leaf1 (LRATCatcher.parseDimacs c1) "examples/php43/leaf1.lrat"
lrat_stream_cnf leaf2 (LRATCatcher.parseDimacs c2) "examples/php43/leaf2.lrat"

theorem both : (LRATCatcher.parseDimacs c1).Unsat ∧ (LRATCatcher.parseDimacs c2).Unsat :=
  ⟨leaf1, leaf2⟩

#print axioms both

/-! The types of the two native axioms, and the check described above. -/

#check @leaf1._native.native_decide.ax_1
#check @leaf2._native.native_decide.ax_1

open Lean Meta

/-- Is `c` declared in a module with root `LRATCatcher` or in this module. -/
def traversed (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `LRATCatcher

/-- The opaque constants reachable from `e`: the constants of `e`, and,
    for each definition declared in a traversed module, the constants of
    its type and value (at most `bound` constants visited). -/
def opaquesFrom (e : Expr) (bound : Nat := 100000) : MetaM (Array Name × Nat) := do
  let env ← getEnv
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut found : Array Name := #[]
  while true do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      if seen.size ≥ bound then throwError "traversal bound {bound} reached"
      seen := seen.insert c
      match env.find? c with
      | some (.opaqueInfo _) => found := found.push c
      | some (.defnInfo v) =>
        if traversed env c then
          todo := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ todo
      | _ => pure ()
  return (found, seen.size)

/-- Control for the traversal: an opaque constant behind a definition. -/
opaque ctlOpaque : Nat
def ctlUsesOpaque : Nat := ctlOpaque + 1

run_meta do
  let env ← getEnv
  let ns := `LRATCatcher.Tests.TwoStreamTest
  for (n, path) in [(`leaf1, "examples/php43/leaf1.lrat"), (`leaf2, "examples/php43/leaf2.lrat")] do
    let thm := ns ++ n
    -- the theorem's formula: `thm : CNF.Unsat t`
    let some ci := env.find? thm | throwError "{thm} missing"
    let t ← match ci.type.getAppFn.constName?, ci.type.getAppArgs with
      | some ``Std.Sat.CNF.Unsat, #[_, t] => pure t
      | _, _ => throwError "{thm}: unexpected type {ci.type}"
    -- exactly one native axiom
    let axs := env.constants.toList.filterMap fun (c, _) =>
      if (thm ++ `_native).isPrefixOf c then some c else none
    let [ax] := axs | throwError "{thm}: expected one native axiom, found {axs}"
    let some (.axiomInfo v) := env.find? ax | throwError "{ax} is not an axiom"
    -- `decide (streamAcceptsAt path t streamFuel = true) = true`
    let some (_, lhs, rhs) := v.type.eq? | throwError "{ax}: not an equation: {v.type}"
    unless rhs.isConstOf ``Bool.true && lhs.isAppOfArity ``Decidable.decide 2 do
      throwError "{ax}: not `decide _ = true`: {v.type}"
    let some (_, sa, tr) := (lhs.getArg! 0).eq? | throwError "{ax}: no equation under decide"
    unless tr.isConstOf ``Bool.true && sa.isAppOfArity ``LRATCatcher.streamAcceptsAt 3 do
      throwError "{ax}: not `streamAcceptsAt _ _ _ = true`: {v.type}"
    unless sa.getArg! 0 == mkStrLit path do
      throwError "{ax}: path {sa.getArg! 0}, expected {path}"
    unless sa.getArg! 1 == t do
      throwError "{ax}: formula {sa.getArg! 1} is not the formula {t} of {thm}"
    unless sa.getArg! 2 == mkConst ``LRATCatcher.streamFuel do
      throwError "{ax}: fuel {sa.getArg! 2}, expected streamFuel"
    let (ops, nSeen) ← opaquesFrom v.type
    unless ops.isEmpty do throwError "{ax} reaches the opaque constants {ops}"
    logInfo m!"{ax}: decide (streamAcceptsAt {path} t streamFuel = true) = true with t the formula of {thm}; {nSeen} constants reached, none opaque"
  -- positive control for the traversal: an opaque constant reached through
  -- a definition of this module is found
  let (ops, _) ← opaquesFrom (mkConst (ns ++ `ctlUsesOpaque))
  unless ops.contains (ns ++ `ctlOpaque) do
    throwError "control: opaque constant behind a definition not found: {ops}"

end LRATCatcher.Tests.TwoStreamTest
