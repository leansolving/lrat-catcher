import LRATCatcher.Reflect
import LRATCatcher.Rup

/-!
  # LRATCatcher.RupCmd — commands for the RUP-only kernel checker

  * `lrat_reflect +rup name "f.cnf" "f.lrat" [chunk]` registers
    `name : «cnf as a literal term».Unsat`, the statement of
    `lrat_reflect +kernel`, compared with `cnfLiteralUnsatType` of the parsed
    file.
  * `lrat_reflect_cnf +rup name (cnfTerm) "f.cnf" "f.lrat" [chunk]`
    registers `name : cnfTerm.Unsat` for a Lean-defined `CNF Nat` (any term,
    for example `gen 9`), as `lrat_reflect_cnf +kernel` does. The emitter
    does not evaluate the user's term: the clause table is computed from the
    DIMACS file. The kernel compares the table with the term itself
    (`inputM t 0 (litLists cnfTerm)`, or `inputM t 0 L` if the term is
    `CNF.mk (List.map CNF.Clause.ofLiterals L).toArray`): slot by slot, the
    literal sets of the term's clauses with those of the file, which must
    have as many clauses as the term; literal order and repeated literals
    are not compared. A file that differs from the term in this sense makes
    the command fail with the error "lrat_reflect_cnf +rup: the clauses of
    the term, as sets of literals slot by slot, do not agree with the
    clauses of "f.cnf" (or their number differs): …".

  Both run the checker of `LRATCatcher/Rup.lean` in the kernel: the
  certificate is renumbered (input clauses keep slots `0 … m-1`, the added
  clauses follow in order), deletions are dropped, each hint is annotated
  with the atom it sets, and the steps are checked in chunks of `chunk`
  steps (default 250), each a separate kernel-checked theorem. RUP steps
  only: a RAT step before the first empty clause is an error (use
  `+kernel`); actions after the first empty clause are ignored, as in
  `+kernel`. The emitter is not trusted: the final theorem holds for
  whatever tree, steps and annotations it supplies (`unsat_of_parts`).

  Auxiliary constants added under `name` (each checked by the kernel when
  it is added, before the next one, with `debug.skipKernelTC` set to
  false), in this order: `name.tree` (the clause table, `MTree`),
  `name.inp : (inputM name.tree 0 cls && cls.length == m) = true` (`m` the
  number of clauses of the file), `name.s<i>` (the steps of chunk `i`,
  `i = 0, 1, …`), `name.ok<i> : stepsM name.tree k_i name.s<i> = true`,
  `name.steps` (the chunks appended), `name.refute : ¬ ∃ a, ∀ c ∈ cls,
  ∃ l ∈ c, a l.1 = l.2` (by `unsat_of_input`) and `name.unsat`, the
  statement. Here `cls` is, in term mode, `L` if the term is
  `CNF.mk (List.map CNF.Clause.ofLiterals L).toArray` (`name.unsat` by
  `cnf_unsat_of`) and `litLists cnfTerm` otherwise (`name.unsat` by
  `unsat_of_literals`), and in file mode the literal lists `[l₁, …]` of the
  formula `CNF.mk #[ofLiterals l₁, …]` (`name.unsat` by `cnf_unsat_of`).
  `name.refute` is a public result of the command: its name and this form
  of its statement are kept in later versions (README, `+rup` section).
  Before anything is added, each
  of these names must be new, also as a private name
  (`checkNotAlreadyDeclared`). The theorem `name` is `name.unsat`, added
  through `elabTheoremGuarded` in kernel mode: its type must be the type of
  `name.unsat`, and its axioms the standard ones, in term mode also the
  axioms of the constants of the user's term. The command fails if the
  option `debug.skipKernelTC` is set. On a thrown error the command state is
  restored, so none of these constants remains; an error that is only
  logged (a warning of the DIMACS validation under `warningAsError`) does
  not undo the command.

  Scaling: a clause's masks have one bit per atom up to its largest atom,
  so the kernel's cost per hint and the size of `name.tree` grow with
  (number of clauses) × (largest variable). The kernel evaluates `2 ^ v`
  up to `v = 2 ^ 24 = 16,777,216` (atom `v` is DIMACS variable `v + 1`):
  on Lean v4.37.0 `2 ^ 16777216` is evaluated and `2 ^ 16777217` is refused
  with "(kernel) the kernel refused to evaluate `Nat.pow` because the
  result would exceed the maximum numeral size" (the message names the
  environment variable `LEAN_NAT_MAX_SIZE`). A formula with a larger atom
  makes the command fail with that error.
-/

open Lean Elab Command Meta
open Std.Sat Std.Tactic.BVDecide.LRAT

namespace LRATCatcher.Rup

/-! ## Expression builders (untrusted) -/

private def natT : Expr := mkConst ``Nat
private def boolT : Expr := mkConst ``Bool
private def litT : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) natT boolT
private def pairT : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) natT natT
private def listT (ty : Expr) : Expr := mkApp (mkConst ``List [.zero]) ty

private def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [.zero]) ty)

private def pairE (a b : Nat) : Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natT natT (mkRawNatLit a) (mkRawNatLit b)

/-- The Braun tree of the slot masks `xs` as a literal `MTree` term: the
    subtree for `(off, st)` holds the global positions `off + st * j`. The
    depth is at most `log₂ xs.size + 1`, so the fuel `xs.size + 1` of
    `braunE` suffices (structural recursion on the fuel: no `partial`). -/
private def braunAux (xs : Array (Nat × Nat)) : Nat → Nat → Nat → Expr
  | 0, _, _ => mkConst ``MTree.leaf
  | fuel + 1, off, st =>
    if off < xs.size then
      mkApp4 (mkConst ``MTree.node) (braunAux xs fuel (off + st) (2 * st))
        (mkRawNatLit xs[off]!.1) (mkRawNatLit xs[off]!.2) (braunAux xs fuel (off + 2 * st) (2 * st))
    else mkConst ``MTree.leaf

private def braunE (xs : Array (Nat × Nat)) : Expr := braunAux xs (xs.size + 1) 0 1

/-- Masks of a literal list (the same value as `toMask`). -/
private def maskOf (c : List (Nat × Bool)) : Nat × Nat :=
  c.foldl (fun (p, n) (v, b) => if b then (p ||| 2 ^ v, n) else (p, n ||| 2 ^ v)) (0, 0)

/-! ## Renumbering and annotation (untrusted) -/

/-- Native propagation of step `k` (slot `k`) along its hints: the atom each
    hint sets (0 for the conflicting one). Stops at the first conflict. -/
private def annotate (masks : Array (Nat × Nat)) (k : Nat) (hints : List Nat) :
    Except String (List (Nat × Nat)) := do
  let (P0, N0) := masks[k]!
  let mut T := N0
  let mut F := P0
  let mut out : Array (Nat × Nat) := #[]
  for h in hints do
    let (P, N) := masks[h]!
    let rp := P ^^^ (P &&& F)
    let rn := N ^^^ (N &&& T)
    if rp == 0 && rn == 0 then
      out := out.push (h, 0); return out.toList
    else if rp == 0 then
      let u := rn.log2
      if rn != 2 ^ u then throw s!"hint slot {h} is not unit"
      out := out.push (h, u); F := F ||| rn
    else
      let u := rp.log2
      if rn != 0 || rp != 2 ^ u then throw s!"hint slot {h} is not unit"
      out := out.push (h, u); T := T ||| rp
  throw "the hints end without a conflict"

/-- Errors of `renumber`. -/
private inductive RenumberError where
  | rat (id : Nat)
  | unknownHint (id hint : Nat)
  | noEmpty

/-- Renumber a RUP-only certificate: input clause `i` (id `i + 1`) gets slot
    `i`, the added clauses get slots `m, m+1, …` in order, deletions are
    dropped, and the certificate ends at its first empty clause. Returns the
    added clauses, their hints as slots, and their certificate ids. -/
private def renumber (m : Nat) (proof : List IntAction) :
    Except RenumberError (Array (List (Nat × Bool)) × Array (List Nat) × Array Nat) := do
  let mut map : Std.HashMap Nat Nat := {}
  for i in [1:m+1] do map := map.insert i (i - 1)
  let mut cls : Array (List (Nat × Bool)) := #[]
  let mut steps : Array (List Nat) := #[]
  let mut ids : Array Nat := #[]
  let mut next := m
  for a in proof do
    let mapHints (id : Nat) (h : Array Nat) : Except RenumberError (List Nat) :=
      h.toList.mapM fun x => match map.get? x with
        | some y => .ok y
        | none => .error (.unknownHint id x)
    match a with
    | .addRup id c h =>
      steps := steps.push (← mapHints id h); cls := cls.push (c.toList.filterMap intLitK)
      ids := ids.push id
      map := map.insert id next; next := next + 1
    | .addEmpty id h =>
      steps := steps.push (← mapHints id h); cls := cls.push []; ids := ids.push id
      return (cls, steps, ids)
    | .addRat id .. => throw (.rat id)
    | .del _ => pure ()
  throw .noEmpty

/-! ## Declarations -/

/-- Add a declaration and check it in the kernel now (not in a background
    task), without heartbeat limit, so that a failed check is an error at
    this point of the command; `debug.skipKernelTC` is set to false, so the
    kernel checks the declaration whatever the options in scope say. -/
private def addNow (d : Declaration) : CommandElabM Unit :=
  liftCoreM <| withOptions
    (fun o => debug.skipKernelTC.set
      (maxRecDepth.set (maxHeartbeats.set (Elab.async.set o false) 0) 1000000) false) <|
    addDecl d

private def addDef (nm : Name) (ty v : Expr) : CommandElabM Unit :=
  addNow <| .defnDecl
    { name := nm, levelParams := [], type := ty, value := v, hints := .regular 0, safety := .safe }

private def addThm (nm : Name) (ty v : Expr) : CommandElabM Unit :=
  addNow <| .thmDecl { name := nm, levelParams := [], type := ty, value := v }

/-- `name : lhs = true` proved by `of_decide_eq_true (Eq.refl true)`, the
    term of `decide +kernel`: the kernel evaluates `lhs`. -/
private def addKernelCheck (nm : Name) (lhs : Expr) : CommandElabM Unit := do
  let prop := mkApp3 (mkConst ``Eq [1]) boolT lhs (mkConst ``Bool.true)
  let inst := mkApp2 (mkConst ``instDecidableEqBool) lhs (mkConst ``Bool.true)
  let pf := mkApp3 (mkConst ``of_decide_eq_true) prop inst
    (mkApp2 (mkConst ``Eq.refl [1]) boolT (mkConst ``Bool.true))
  addThm nm prop pf

/-- The fully qualified name under which `theorem n` is declared here. -/
private def declBase (n : Ident) : CommandElabM Name := do
  if (`_root_).isPrefixOf n.getId then return n.getId.replacePrefix `_root_ .anonymous
  return (← getCurrNamespace) ++ n.getId

/-- Elaborate the formula term `t : CNF Nat` (closed, no `sorry`). -/
private def elabCnfTerm (cmdName : String) (t : Term) : CommandElabM Expr := liftTermElabM do
  let e ← Term.elabTermEnsuringType t (some (mkApp (mkConst ``Std.Sat.CNF [.zero]) natT))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasSorry then
    throwError "{cmdName}: the formula term did not elaborate to a closed `CNF Nat` term"
  return e

/-- How the refutation of the literal lists becomes the statement. -/
private structure Bridge where
  /-- the literal lists that the kernel compares with the table (`inputM`) -/
  clsE : Expr
  /-- the statement `F.Unsat` as an `Expr` -/
  unsatT : Expr
  /-- the proof of `unsatT` from a proof of `¬ ∃ a, ∀ c ∈ clsE, …` -/
  unsatV : Expr → Expr
  /-- term mode: the DIMACS file, named in the error when the kernel
      rejects `name.inp` (the term's clauses differ from the file's) -/
  cnfFile? : Option String := none

/-- The emitter. `input` are the clauses of the formula as literal lists
    (computed outside the kernel), `cnfT` the syntax of the statement's
    formula. The final theorem's type must be `br.unsatT`, the statement of
    the kernel-checked `name.unsat`. -/
private def rupEmit (cmdName : String) (n : Ident) (cnfT : Term) (br : Bridge)
    (input : List (List (Nat × Bool))) (proof : Array IntAction) (chunk : Nat) :
    CommandElabM Unit := do
  checkKernelTC s!"{cmdName} +rup"
  let m := input.length
  let (added, steps, ids) ← match renumber m proof.toList with
    | .ok r => pure r
    | .error (.rat id) => throwError "{cmdName} +rup: the certificate has a RAT step \
        (clause id {id}); the +rup checker accepts RUP steps only. Use \
        `{cmdName} +kernel` for certificates with RAT steps"
    | .error (.unknownHint id h) => throwError "{cmdName} +rup: step {id} of the certificate \
        uses the hint {h}, which is not an earlier clause id"
    | .error .noEmpty => throwError "{cmdName} +rup: the certificate derives no empty clause"
  let masks := (input.toArray ++ added).map maskOf
  let mut ann : Array (List (Nat × Nat)) := #[]
  for j in [0:steps.size] do
    match annotate masks (m + j) steps[j]! with
    | .ok a => ann := ann.push a
    | .error e => throwError "{cmdName} +rup: step {ids[j]!} of the certificate is not a \
        RUP step for this formula: {e}"
  let e := m + steps.size - 1
  let base ← declBase n
  let nChunks := (ann.size + chunk - 1) / chunk
  -- the auxiliary names must be new, also as private names (Lean's check
  -- for a declaration command; `addDecl` does not make it)
  let auxNames := [`tree, `steps, `inp, `refute, `unsat].map (base ++ ·) ++
    (List.range nChunks).flatMap fun i =>
      [base ++ Name.mkSimple s!"s{i}", base ++ Name.mkSimple s!"ok{i}"]
  for nm in auxNames do
    try checkNotAlreadyDeclared nm
    catch ex => throwError "{cmdName} +rup: the auxiliary constant `{nm}` cannot be added: \
      {ex.toMessageData}"
  let stepT := listT pairT
  let stepsT := listT stepT
  let treeE := mkConst (base ++ `tree)
  addDef (base ++ `tree) (mkConst ``MTree) (braunE masks)
  -- input check against the formula of the statement, before the chunks: the
  -- input slots and the number of input clauses in one kernel check, so that
  -- the kernel evaluates `clsE` once (`unsat_of_input`)
  let clsE := br.clsE
  let inpN := base ++ `inp
  let lenEqE := mkApp4 (mkConst ``BEq.beq [.zero]) natT
    (mkApp2 (mkConst ``instBEqOfDecidableEq [.zero]) natT (mkConst ``instDecidableEqNat))
    (mkApp2 (mkConst ``List.length [.zero]) (listT litT) clsE) (mkRawNatLit m)
  try
    addKernelCheck inpN
      (mkApp2 (mkConst ``and) (mkApp3 (mkConst ``inputM) treeE (mkRawNatLit 0) clsE) lenEqE)
  catch ex =>
    -- `of_decide_eq_true (Eq.refl true)` is rejected with this error when the
    -- check does not reduce to `true` in the kernel: when it evaluates to
    -- `false` (the likely cause named in the message), and also when its
    -- reduction gets stuck (for example behind an opaque constant); other
    -- kernel errors (numeral size, deep recursion, interruption) are passed
    -- on unchanged
    let some file := br.cnfFile? | throw ex
    unless (← ex.toMessageData.toString).startsWith "(kernel) application type mismatch" do
      throw ex
    throwError "{cmdName} +rup: the clauses of the term, as sets of literals slot by slot, \
      do not agree with the clauses of \"{file}\" (or their number differs): the kernel \
      check of `{inpN}` failed"
  -- chunks: `name.s<i>` and `name.ok<i> : stepsM name.tree k_i name.s<i> = true`
  let mut chunkInfo : Array (Name × Nat) := #[]
  let mut k := m
  for i in [0:nChunks] do
    let part := ann.extract (i * chunk) ((i + 1) * chunk)
    let sN := base ++ Name.mkSimple s!"s{i}"
    addDef sN stepsT
      (listE stepT (part.toList.map fun hs => listE pairT (hs.map fun (h, u) => pairE h u)))
    addKernelCheck (base ++ Name.mkSimple s!"ok{i}")
      (mkApp3 (mkConst ``stepsM) treeE (mkRawNatLit k) (mkConst sN))
    chunkInfo := chunkInfo.push (sN, k)
    k := k + part.size
  let nC := chunkInfo.size
  -- the suffixes `suf[i] = s_i ++ (s_{i+1} ++ (… ++ s_{nC-1}))`, built once
  -- from the back, so that they share their subterms; `name.steps` is `suf[0]`
  let appE (a b : Expr) := mkApp3 (mkConst ``List.append [.zero]) stepT a b
  let mut suf : Array Expr := Array.replicate nC (mkConst chunkInfo[nC - 1]!.1)
  for i' in [1:nC] do
    let i := nC - 1 - i'
    suf := suf.set! i (appE (mkConst chunkInfo[i]!.1) suf[i + 1]!)
  let stepsN := base ++ `steps
  addDef stepsN stepsT suf[0]!
  -- composition of the chunk theorems by `stepsM_append_of`
  let okE (i : Nat) := mkConst (base ++ Name.mkSimple s!"ok{i}")
  let mut pfE := okE (nC - 1)
  for i' in [0:nC - 1] do
    let i := nC - 2 - i'
    let (sN, ki) := chunkInfo[i]!
    let k' := chunkInfo[i + 1]!.2
    pfE := mkAppN (mkConst ``stepsM_append_of)
      #[treeE, mkConst sN, suf[i + 1]!, mkRawNatLit ki, mkRawNatLit k', okE i, pfE,
        mkApp2 (mkConst ``Eq.refl [1]) natT (mkRawNatLit k')]
  let hget := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [.zero]) pairT)
    (mkApp2 (mkConst ``Option.some [.zero]) pairT (pairE 0 0))
  let addE := mkApp4 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) natT natT natT
    (mkApp2 (mkConst ``instHAdd [.zero]) natT (mkConst ``instAddNat))
  -- `e < m + name.steps.length`: the literal `m`, no evaluation of `clsE`
  let he := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit (e + 1))
    (mkApp2 addE (mkRawNatLit m)
      (mkApp2 (mkConst ``List.length [.zero]) stepT (mkConst stepsN)))
    (mkApp2 (mkConst ``Eq.refl [1]) boolT (mkConst ``Bool.true))
  let refuteV := mkAppN (mkConst ``unsat_of_input)
    #[clsE, treeE, mkConst stepsN, mkRawNatLit m, mkRawNatLit e, mkConst inpN, pfE, he, hget]
  -- `¬ ∃ a, ∀ c ∈ clsE, ∃ l ∈ c, a l.1 = l.2` (the conclusion of
  -- `unsat_of_input`, instantiated; no definitional unfolding here)
  let refuteT ← liftTermElabM (inferType refuteV)
  let refuteN := base ++ `refute
  addThm refuteN refuteT refuteV
  -- the statement, proved by the bridge lemma (kernel-checked here)
  let unsatN := base ++ `unsat
  addThm unsatN br.unsatT (br.unsatV (mkConst refuteN))
  -- the final theorem, through the library's guard
  let unsatI := mkCIdent unsatN
  let cmd ← `(command|
    set_option maxRecDepth 1000000 in
    set_option maxHeartbeats 0 in
    theorem $n : Std.Sat.CNF.Unsat ($cnfT : Std.Sat.CNF Nat) := $unsatI)
  -- the final type must be the statement that the kernel checked for `name.unsat`
  elabTheoremGuarded cmdName n (some br.unsatT) (kernel := true) cmd

/-- Run `act` (which adds the auxiliary constants and the theorem) with
    `maxRecDepth` 1000000 (large formula and certificate terms, as the
    `set_option` of `emitKernelTheorem`); on any error restore the command
    state from before, so no constant remains. -/
private def withRollback (act : CommandElabM Unit) : CommandElabM Unit := do
  let s ← get
  modify fun st => { st with maxRecDepth := 1000000 }
  try withScope (fun sc => { sc with opts := maxRecDepth.set sc.opts 1000000 }) act
  catch e => restoreCommandState s; throw e
  modify fun st => { st with maxRecDepth := s.maxRecDepth }

/-- File mode: the statement's formula is the literal `CNF.mk #[ofLiterals l₁, …]`
    (`cnfLiteralUnsatType`); the kernel compares the table with the plain
    literal lists `[l₁, …]` and `cnf_unsat_of` turns the refutation into the
    statement (a definitional unfolding of `List.map ofLiterals`, no
    evaluation of `ofLiterals`). -/
private def fileBridge (cnf : CNF Nat) : Bridge :=
  let litE (v : Nat) (b : Bool) : Expr :=
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natT boolT (mkNatLit v) (toExpr b)
  let clsE := listE (listT litT) (cnf.clauses.toList.map fun c =>
    listE litT (c.literals.map fun (v, b) => litE v b))
  { clsE, unsatT := cnfLiteralUnsatType cnf, unsatV := mkApp2 (mkConst ``cnf_unsat_of) clsE }

/-- Term mode: the statement's formula is the user's term `F`. If `F` is
    syntactically `CNF.mk (List.map CNF.Clause.ofLiterals L).toArray` (as
    elaborated, nothing unfolded), the kernel compares the table with `L`
    (evaluating `L`) and `cnf_unsat_of` gives `F.Unsat`; this spares the
    kernel the evaluation of `ofLiterals` and `Clause.literals` for every
    clause. Otherwise the kernel compares the table with `litLists F`
    (evaluating `F`) and `unsat_of_literals` gives `F.Unsat`. Either way the
    proof of `name.unsat` is checked against `cnfUnsatType F` by the kernel,
    so the choice is not trusted. -/
private def termBridge (cnfE : Expr) (cnfFile : String) : Bridge :=
  match ofLiteralsList? cnfE with
  | some L =>
    { clsE := L, unsatT := cnfUnsatType cnfE, unsatV := mkApp2 (mkConst ``cnf_unsat_of) L,
      cnfFile? := some cnfFile }
  | none =>
    { clsE := mkApp (mkConst ``litLists) cnfE, unsatT := cnfUnsatType cnfE,
      unsatV := mkApp2 (mkConst ``unsat_of_literals) cnfE, cnfFile? := some cnfFile }
where
  /-- `L` if `e` is `CNF.mk (List.toArray (List.map CNF.Clause.ofLiterals L))`. -/
  ofLiteralsList? (e : Expr) : Option Expr := do
    let (``Std.Sat.CNF.mk, #[_, arr]) := e.consumeMData.getAppFnArgs | none
    let (``List.toArray, #[_, mp]) := arr.consumeMData.getAppFnArgs | none
    let (``List.map, #[_, _, f, L]) := mp.consumeMData.getAppFnArgs | none
    let (``Std.Sat.CNF.Clause.ofLiterals, #[_]) := f.consumeMData.getAppFnArgs | none
    return L

/-- The chunk size of an invocation (default 250); 0 is an error. -/
private def chunkOf (cmdName : String) (c? : Option (TSyntax `num)) : CommandElabM Nat := do
  let c := c?.map (·.getNat) |>.getD 250
  if c == 0 then throwError "{cmdName} +rup: the chunk size must be positive (got 0)"
  return c

end LRATCatcher.Rup

namespace LRATCatcher
open LRATCatcher.Rup

/-- `lrat_reflect +rup name "f.cnf" "f.lrat" [chunk]`: as
    `lrat_reflect +kernel` (same statement
    `name : «cnf as a literal term».Unsat`, compared by
    `elabTheoremChecked`), checked by the RUP-only kernel checker
    (`LRATCatcher.Rup`) in chunks of `chunk` steps (default 250). RAT steps
    are an error; use `lrat_reflect +kernel` for them. Adds the auxiliary
    constants listed in `LRATCatcher/RupCmd.lean`. -/
elab "lrat_reflect " "+" noWs &"rup" ppSpace n:ident ppSpace cnfFile:str ppSpace lratFile:str
    c:(ppSpace num)? : command => do
  let chunk ← chunkOf "lrat_reflect" c
  let cnfStr ← loadCnf cnfFile
  let (_, proof) ← loadLrat "lrat_reflect" lratFile
  let cnf := parseDimacs cnfStr
  withRollback do
    Rup.rupEmit "lrat_reflect" n (cnfLiteralTerm cnf) (Rup.fileBridge cnf)
      (cnf.clauses.toList.map (·.literals)) proof chunk

/-- `lrat_reflect_cnf +rup name (cnfTerm) "f.cnf" "f.lrat" [chunk]`: as
    `lrat_reflect_cnf +kernel` (statement `name : cnfTerm.Unsat` with the
    user's term), checked by the RUP-only kernel checker in chunks of
    `chunk` steps (default 250). The clause table is computed from the
    DIMACS file `f.cnf` (the rendering of the term the certificate was made
    for); the file is not part of the statement: the kernel compares the
    table with the term (`name.inp`, see `Rup.termBridge`), slot by slot the
    literal sets of the term's clauses with those of the file (the same
    number of clauses; literal order and repeated literals are not
    compared), so a file whose clauses differ from the term's in this sense
    makes the command fail. RAT steps before the first empty clause are an
    error; use `lrat_reflect_cnf +kernel` for them. -/
elab "lrat_reflect_cnf " "+" noWs &"rup" ppSpace n:ident ppSpace "(" cnfTerm:term ")" ppSpace
    cnfFile:str ppSpace lratFile:str c:(ppSpace num)? : command => do
  let chunk ← chunkOf "lrat_reflect_cnf" c
  -- the DIMACS file is data for the emitter only, not part of the statement
  let cnf := parseDimacs (← loadCnf cnfFile)
  let (_, proof) ← loadLrat "lrat_reflect_cnf" lratFile
  withRollback do
    let cnfE ← Rup.elabCnfTerm "lrat_reflect_cnf" cnfTerm
    -- the statement is the user's term; the final theorem's type is compared
    -- with `cnfUnsatType cnfE`, the type of the kernel-checked `name.unsat`
    Rup.rupEmit "lrat_reflect_cnf" n cnfTerm (Rup.termBridge cnfE cnfFile.getString)
      (cnf.clauses.toList.map (·.literals)) proof chunk

end LRATCatcher
