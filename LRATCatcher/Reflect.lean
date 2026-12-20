import LRATCatcher.Basic
import LRATCatcher.Kernel
import Std.Tactic.BVDecide.LRAT
import Lean

/-!
  # LRATCatcher.Reflect — reflection-based import of LRAT certificates

  Builds on the formally verified LRAT checker in Lean core
  (`Std.Tactic.BVDecide.LRAT`): `check_sound` converts a successful Boolean
  check into `cnf.Unsat`. The commands below read the CNF/LRAT files at
  elaboration time, embed their contents as string literals, and discharge
  the Boolean check with `native_decide` (compiled native evaluation; trust
  base = kernel + compiler, as for `bv_decide`).

  Two entry points:
  * `lrat_reflect name "f.cnf" "f.lrat"` —
      registers `name : (LRATCatcher.parseDimacs «f.cnf contents»).Unsat`;
      the DIMACS string and the (auditable) parser are part of the statement.
  * `lrat_reflect_cnf name (cnfTerm) "f.lrat"` —
      registers `name : cnfTerm.Unsat` for a Lean-defined `CNF Nat`;
      no parser in the statement — the form used with verified encodings.

  Kernel mode: `lrat_reflect +kernel`, `lrat_reflect_cnf +kernel` and
  `lrat_decide +kernel` embed the certificate as a pre-parsed `List IntAction`
  term (`lrat_reflect` and `lrat_decide` also the CNF as a literal term) and
  discharge `checkKernel` with `decide +kernel`, without native evaluation.
  `lrat_decide name "f.cnf"` runs the SAT solver at elaboration time
  (`runSolver`) and imports its certificate as `lrat_reflect` does. Every
  command checks the axioms of the theorem it adds (`elabTheoremGuarded`); the
  commands whose statement is determined by a file also compare the statement
  with an `Expr` built from the file content (`elabTheoremChecked`). The
  generated modules use `lrat_dimacs_def` and `lrat_assert_unsat`. Details:
  README, section "Trust base".

  File paths are interpreted relative to the directory where Lean is invoked
  (the package root under `lake build`).

  **Caveat (build staleness):** certificate files are read at elaboration time
  and are *not* tracked as build dependencies by Lake. After changing a `.cnf`
  or `.lrat` file, make a content change to the importing `.lean` file (e.g.
  edit a comment) and run `lake build`; `touch` is not sufficient (Lake caches
  by content hash, and replays failed builds too), so a stale `.olean` would
  keep the previously embedded contents. `lake lean <file>` re-checks the file
  with the precompiled library loaded (`lake env lean <file>` also re-checks,
  but runs the project's code in the interpreter); neither writes an `.olean`,
  so a later `lake build` still replays the old result.

  Solver invocation: produce certificates with `cadical --lrat --no-binary`.
  Certificates that introduce extension variables (CaDiCaL's bounded variable
  addition, option `--factor`) are checked like any other, since the checker
  of this toolchain has no variable bound; `--no-factor` is optional.
-/

open Lean Elab Command
open Std.Sat Std.Tactic.BVDecide.LRAT

namespace LRATCatcher

/-! ## Checker wrappers and soundness -/

/-- Check an LRAT certificate (text format) against a Lean-defined CNF.
    Returns `false` on parse failure, so failures are always sound. -/
def checkLratCnf (cnf : CNF Nat) (lratStr : String) : Bool :=
  match parseLRATProof lratStr.toUTF8 with
  | .ok proof => check proof cnf
  | .error _ => false

theorem checkLratCnf_sound (cnf : CNF Nat) (lratStr : String)
    (h : checkLratCnf cnf lratStr = true) : cnf.Unsat := by
  unfold checkLratCnf at h
  split at h
  next proof _ => exact check_sound proof cnf h
  next => exact Bool.noConfusion h

/-- Check an LRAT certificate against a DIMACS string. -/
def checkLrat (cnfStr lratStr : String) : Bool :=
  checkLratCnf (parseDimacs cnfStr) lratStr

theorem checkLrat_sound (cnfStr lratStr : String)
    (h : checkLrat cnfStr lratStr = true) : (parseDimacs cnfStr).Unsat :=
  checkLratCnf_sound (parseDimacs cnfStr) lratStr h

/-! ## Elaboration-time helpers -/

/-- Read a file at elaboration time, with a friendly error. -/
def readFile' (path : String) : CommandElabM String := do
  try
    IO.FS.readFile (System.FilePath.mk path)
  catch e =>
    throwError "cannot read '{path}': {e.toMessageData}"

/-- Elaboration-time validation of DIMACS text (`checkDimacsText`): an
    error for an unrecognized line, a malformed header, a non-integer token in
    a clause line, or an unterminated last clause; warnings for an empty
    clause and for counts that disagree with the header. -/
def validateDimacs (path : String) (s : String) : CommandElabM Unit := do
  match checkDimacsText path s with
  | .error msg => throwError msg
  | .ok warnings => for w in warnings do logWarning m!"{w}"

/-- The term `@OfNat.ofNat Nat (nat_lit n) (instOfNatNat (nat_lit n))`. It
    elaborates to `mkNatLit n`, the same `Expr` as the numeral `n : Nat` in a
    context without other `OfNat Nat` instances, and no instance is
    synthesized, so an `OfNat Nat n` instance in scope at the use site of a
    command cannot change the number in its statement. -/
def natLitTerm (n : Nat) : Term := Unhygienic.run do
  let lit := Syntax.mkNumLit (toString n)
  `(@OfNat.ofNat Nat (nat_lit $lit) (instOfNatNat (nat_lit $lit)))

/-! ## Quoting pre-parsed LRAT actions (kernel mode)

In kernel mode the certificate is parsed at elaboration time and embedded as
a `List IntAction` term, so the kernel evaluates only the checker, never the
ByteArray parser. This is sound: wrong actions cannot establish a false
refutation; they may make the check fail, or they may describe another valid
deduction, which the check then accepts. Integers are quoted as
`Int.ofNat`/`Int.negSucc` constructor literals, which the kernel consumes
without `OfNat` unfolding. -/

private instance : Quote Int where
  quote
    | .ofNat n => Syntax.mkCApp ``Int.ofNat #[quote n]
    | .negSucc n => Syntax.mkCApp ``Int.negSucc #[quote n]

private instance : Quote IntAction where
  quote
    | .addEmpty id rup => Syntax.mkCApp ``Action.addEmpty #[quote id, quote rup]
    | .addRup id c rup => Syntax.mkCApp ``Action.addRup #[quote id, quote c, quote rup]
    | .addRat id c p rup rat =>
        Syntax.mkCApp ``Action.addRat #[quote id, quote c, quote p, quote rup, quote rat]
    | .del ids => Syntax.mkCApp ``Action.del #[quote ids]

/-- The literals of a clause as a list term; variables as `natLitTerm`. -/
private def quoteLiterals : List (Std.Sat.Literal Nat) → Term
  | [] => mkCIdent ``List.nil
  | (v, b) :: ls =>
    Syntax.mkCApp ``List.cons #[Syntax.mkCApp ``Prod.mk #[natLitTerm v, quote b], quoteLiterals ls]

/-- A clause is quoted as `CNF.Clause.ofLiterals [literals]`, the form in which
    the CNF literal of a kernel-mode statement can be read. -/
private instance : Quote (CNF.Clause Nat) where
  quote c := Syntax.mkCApp ``Std.Sat.CNF.Clause.ofLiterals #[quoteLiterals c.literals]

/-- `Std.Sat.CNF.mk «clauses of cnf»` as a term: the formula literal of the
    kernel-mode statements (`lrat_reflect +kernel`, `lrat_reflect +rup`),
    which elaborates to the formula of `cnfLiteralUnsatType cnf`. -/
def cnfLiteralTerm (cnf : CNF Nat) : Term :=
  Syntax.mkCApp ``Std.Sat.CNF.mk #[quote cnf.clauses]

/-! ## Statement check

A command builds its theorem as syntax and elaborates it at the use site,
where macros, elaborators, instances and notation declared by the user are
active; a `macro_rules` for `nat_lit 13` or for a string literal changes the
statement. `elabTheoremChecked` compares the declared type with an `Expr`
that the command builds directly from the file content and the numbers it
was given. The builders below give these `Expr`s; in a context without such
declarations they equal what the quotations elaborate to. -/

/-- `Std.Sat.CNF.Unsat f` for `f : CNF Nat`, as an `Expr`. -/
def cnfUnsatType (f : Expr) : Expr :=
  mkApp2 (mkConst ``Std.Sat.CNF.Unsat [.zero]) (mkConst ``Nat) f

/-- `(LRATCatcher.parseDimacs s).Unsat` as an `Expr`: the statement of
    `lrat_reflect`, `lrat_decide`, `lrat_cover_reflect` and `lrat_stream`
    for the DIMACS text `s`. -/
def dimacsUnsatType (s : String) : Expr :=
  cnfUnsatType (mkApp (mkConst ``LRATCatcher.parseDimacs) (mkStrLit s))

/-- `@List.cons ty x₁ (… (@List.nil ty))`: a quoted list after elaboration. -/
private def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [.zero]) ty)

/-- A quoted array after elaboration, following the `Quote (Array α)`
    instance of core: `Array.mkArrayN` for at most 8 elements, else
    `List.toArray` of a list. -/
private def arrayExpr (ty : Expr) (xs : Array Expr) : Expr :=
  if xs.size ≤ 8 then
    mkAppN (mkConst (Name.mkStr2 "Array" s!"mkArray{xs.size}") [.zero]) (#[ty] ++ xs)
  else
    mkApp2 (mkConst ``List.toArray [.zero]) ty (listExpr ty xs.toList)

/-- `Clause.ofLiterals [(v, b), …]` as an `Expr` (the `Quote` instance above,
    variables as `mkNatLit`, polarities as `Bool.true`/`Bool.false`). -/
private def clauseExpr (c : CNF.Clause Nat) : Expr :=
  let lit (v : Nat) (b : Bool) : Expr :=
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Bool) (mkNatLit v) (toExpr b)
  mkApp2 (mkConst ``Std.Sat.CNF.Clause.ofLiterals [.zero]) (mkConst ``Nat)
    (listExpr (mkApp (mkConst ``Std.Sat.Literal [.zero]) (mkConst ``Nat))
      (c.literals.map fun (v, b) => lit v b))

/-- `«cnf as a literal term».Unsat` as an `Expr`: the statement of
    `lrat_reflect +kernel` and `lrat_decide +kernel`. -/
def cnfLiteralUnsatType (cnf : CNF Nat) : Expr :=
  cnfUnsatType <| mkApp2 (mkConst ``Std.Sat.CNF.mk [.zero]) (mkConst ``Nat) <|
    arrayExpr (mkApp (mkConst ``Std.Sat.CNF.Clause [.zero]) (mkConst ``Nat)) (cnf.clauses.map clauseExpr)

/-- The axioms that every proof of a generated theorem may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- An axiom added by native evaluation (`native_decide`, `bv_decide`):
    `Lean.Meta.nativeEqTrue` names it `<declaration>._native.<tactic>.ax_…`. -/
def isNativeAxiom (ax : Name) : Bool :=
  ax.components.contains `_native

/-- The global axioms of native evaluation in earlier Lean versions
    (`Lean.ofReduceBool` and `Lean.ofReduceNat`, the axioms behind
    `Lean.reduceBool` and `Lean.reduceNat` and so behind `native_decide`
    before the per-declaration auxiliary axioms, and `Lean.trustCompiler`). None of them exists in Lean v4.37.0; kernel mode
    rejects them by name (`elabTheoremGuarded`), also as axioms of the
    constants of a user statement. -/
def globalNativeAxioms : List Name :=
  [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- A name split into its user name (without macro scopes and without a
    private prefix `_private.<module>.0`) and its macro scopes
    (`extractMacroScopes`: imported part, context, scope list). A theorem
    whose name comes from a macro (hygiene) has macro scopes; `Name.append`
    moves them to the end, so its native-evaluation axiom is
    `<n>._native.….ax_…` followed by the same scopes. In a file of the
    module system the auxiliary axiom of a public theorem is private. -/
def splitScopedName (n : Name) : Name × Name × Name × List MacroScope :=
  let v := extractMacroScopes n
  (privateToUserName v.name, v.imported, v.ctx, v.scopes)

/-- After `splitScopedName`, `p` and `n` have the same macro scopes and the
    user name of `p` is a (componentwise) prefix of the user name of `n`. -/
def isScopedPrefixOf (p n : Name) : Bool :=
  let (pn, pi, pc, ps) := splitScopedName p
  let (nn, ni, nc, ns) := splitScopedName n
  pi == ni && pc == nc && ps == ns && pn.isPrefixOf nn

/-- `ax_<i>`, `ax_<i>_<j>`, …: the last component of the name of a
    native-evaluation axiom (`Lean.Meta.nativeEqTrue` names it by
    `mkAuxDeclName (_native ++ tactic ++ ax)`, which appends the indices of
    the name generator, `Name.appendIndexAfter`). -/
def isNativeAxComponent : Name → Bool
  | .str _ s => match s.splitOn "_" with
    | "ax" :: idxs@(_ :: _) => idxs.all fun t => !t.isEmpty && t.all Char.isDigit
    | _ => false
  | _ => false

/-- The theorem whose native-evaluation axiom `a` is by the shape of its
    name, `<owner>._native.<tactic>.ax_<i>…` (`isNativeAxComponent`, at least
    one tactic component): the components of `a` before its LAST `_native`
    component, with the macro scopes of `a` (and its private prefix, if
    any). An owner whose name has a `_native` component itself (a namespace
    `_native`) is found. `none` if `a` does not have this shape. -/
def nativeAxiomOwner? (a : Name) : Option Name :=
  let v := extractMacroScopes a
  let cs := v.name.components
  let last := (cs.zipIdx.filterMap fun (c, i) => if c == `_native then some i else none).getLast?
  match cs.getLast?, last with
  | some l, some i =>
    if isNativeAxComponent l && 0 < i && i + 3 ≤ cs.length then
      some { v with name := (cs.take i).foldl Name.appendCore .anonymous }.review
    else none
  | _, _ => none

/-- `a` is named as a native-evaluation axiom of the theorem `thm`: its
    owner by name (`nativeAxiomOwner?`) and `thm` agree after
    `splitScopedName` (same macro scopes, same user name without a private
    prefix; componentwise, so `leaf1` does not own `leaf10._native.…`). -/
def isNativeAxiomOf (thm a : Name) : Bool :=
  match nativeAxiomOwner? a with
  | some o => splitScopedName o == splitScopedName thm
  | none => false

/-- `@Eq Bool e Bool.true`: the type of a native-evaluation axiom
    (`Lean.Meta.nativeEqTrue` declares it as `e = true`). -/
def isNativeAxiomType (t : Expr) : Bool :=
  t.isAppOfArity ``Eq 3 && t.appFn!.appFn!.appArg! == mkConst ``Bool &&
    t.appArg! == mkConst ``Bool.true

/-- `a` is an axiom of `env` whose type is `isNativeAxiomType`. A kernel
    environment (`Environment.checked`): an axiom added during asynchronous
    elaboration of a proof is not found by `Environment.find?`. -/
def hasNativeAxiomType (env : Kernel.Environment) (a : Name) : Bool :=
  match env.find? a with
  | some (.axiomInfo v) => isNativeAxiomType v.type
  | _ => false

/-- The ways in which compiled code (native evaluation) runs other code for
    the constant `n` than its definition, or exports it, following the code
    generator of Lean v4.37.0 (`Lean.Compiler.LCNF.toDecl`, `getDeclInfo?`,
    `shouldGenerateCode`, the `csimp` step of `toLCNF`): the attributes
    `implemented_by`, `extern`, `export`, `init` and `builtin_init` (the value
    is the result of an initializer), a `csimp` rule from or to `n`, and a
    constant `n._unsafe_rec` (`Compiler.mkUnsafeRecName`), which the code
    generator compiles in place of `n`. -/
def codeReplacements (env : Environment) (n : Name) : List String :=
  let csimp := (Compiler.CSimp.ext.getState env).map.fold (init := []) fun acc _ e =>
    if e.fromDeclName == n || e.toDeclName == n then s!"@[csimp] {e.thmName}" :: acc else acc
  let unsafeRec := Compiler.mkUnsafeRecName n
  (match Compiler.getImplementedBy? env n with
    | some m => [s!"@[implemented_by {m}]"] | none => []) ++
  (if isExtern env n then ["@[extern]"] else []) ++
  (match getExportNameFor? env n with
    | some m => [s!"@[export {m}]"] | none => []) ++
  (match getRegularInitFnNameFor? env n with
    | some m => [s!"@[init {m}]"] | none => []) ++
  (if isIOUnitRegularInitFn env n then ["@[init]"] else []) ++
  (match getBuiltinInitFnNameFor? env n with
    | some m => [s!"@[builtin_init {m}]"] | none => []) ++
  (if isIOUnitBuiltinInitFn env n then ["@[builtin_init]"] else []) ++
  (if env.contains unsafeRec then [s!"the constant {unsafeRec} (compiled in its place)"]
    else []) ++ csimp

/-- Roll back to the command state `s` after a rejected command: the
    environment, the scopes (options, namespaces, `open` declarations) and
    the cached `maxRecDepth` of `s`. The messages and info trees of the
    rejected command stay (its errors are reported), as do the name
    generators and the snapshot tasks. -/
def restoreCommandState (s : Command.State) : CommandElabM Unit :=
  modify fun st => { st with env := s.env, scopes := s.scopes, maxRecDepth := s.maxRecDepth }

/-- The names under which a declaration `n` in the current namespace is
    added, the public one or the private one in a `module` file, without
    those already in the environment. -/
def newDeclNames (n : Ident) : CommandElabM (List Name) := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let base := if (`_root_).isPrefixOf n.getId then n.getId.replacePrefix `_root_ .anonymous
    else ns ++ n.getId
  return [base, mkPrivateName env base].filter (!env.contains ·)

/-- Fail if the option `debug.skipKernelTC` is set in the options in effect
    (a `set_option … in` before the command, a `set_option` earlier in the
    file, or `-Ddebug.skipKernelTC=true` on the command line). With it,
    `addDecl` adds declarations without the kernel's type check, so a
    kernel-mode check (`decide +kernel`, the lemmas of `+rup`) would accept
    a false proposition. -/
def checkKernelTC (cmdName : String) : CommandElabM Unit := do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "{cmdName}: the option `debug.skipKernelTC` is set: with it the kernel adds \
      declarations without checking them, so kernel mode does not run; the theorem was not added"

/-- `elabTheoremGuarded cmdName n expected? kernel cmd`: elaborate `cmd`, a
    command that declares the theorem `n`, then check the declaration that the
    kernel accepted (`Environment.checked`, which waits for asynchronous
    elaboration of the proof):

    * with `kernel = true`, before `cmd`: the option `debug.skipKernelTC` is
      not set in the options in effect (`checkKernelTC`);
    * `n` was added, as a theorem;
    * with `expected? = some e`: its type is `e` (`Expr` equality `==`, see
      `elabTheoremChecked`);
    * its axioms (`collectAxioms`): no `sorryAx`; every other axiom is one of
      `standardAxioms`, or a native-evaluation axiom of this theorem (named
      `<n>._native.<tactic>.ax_<i>…` after separating macro scopes and a
      private prefix, `isNativeAxiomOf`; of type `e = true`; added by this
      command: not in the environment before `cmd`), or an axiom of a constant of the statement (the user's
      formula term of the `_cnf` commands, which may use axioms of its own);
      with `kernel = true` no native-evaluation axiom at all (a `_native`
      name component, `isNativeAxiom`, or a name in `globalNativeAxioms`),
      also not one of the statement.

    On a violation the environment, the scopes (options, namespaces,
    `open` declarations) and the cached `maxRecDepth` are restored to their
    state before `cmd` (`restoreCommandState`), so the
    theorem and the declarations made by `cmd` are not added; the messages of
    `cmd` are kept, and an error naming the violation is thrown. This catches
    a proof replaced by `sorry` (option `debug.proofAsSorry`, a syntax handler
    rewriting the `native_decide` or `decide +kernel` tactic, a failed check
    elaborated with error recovery) and a proof that uses another axiom.

    Not covered: the axioms of the constants of a user-given statement are
    allowed as they are, also when the proof uses them and in kernel mode
    (so "no native evaluation" holds for a user statement only up to what
    its constants carry: an axiom of native evaluation under a name without
    a `_native` component and outside `globalNativeAxioms` is allowed
    there). With `kernel = true`, `debug.skipKernelTC` set inside `cmd` (a
    macro in scope that wraps the generated command or its tactic in
    `set_option debug.skipKernelTC true in`) is not seen: the declarations of
    `cmd` are then not checked by the kernel.

    Boundary (README, section "Trust base"): the checks cover what the
    context of use can do by ordinary means (instances, notation,
    coercions, macros and elaborators acting on the syntax the command
    generates, options that replace proofs). They are not a sandbox: a file
    that runs its own meta code (`addDecl`, `modifyEnv`, attribute
    handlers), declares axioms, or installs compiled-code replacements
    (`implemented_by`, `extern`, `export`, `csimp`, `init`, an
    `_unsafe_rec` constant) for constants the statement or proof mentions
    can make native evaluation compute something other than the kernel
    term, as with `native_decide` in plain Lean; an axiom that such code
    adds during `cmd` under the name and type of an own native-evaluation
    axiom counts as one (the check reads names and types, it does not
    re-run the evaluation). -/
def elabTheoremGuarded (cmdName : String) (n : Ident) (expected? : Option Expr)
    (kernel : Bool) (cmd : Syntax) : CommandElabM Unit := do
  if kernel then checkKernelTC cmdName
  let s ← get
  let env := s.env
  let restore : CommandElabM Unit := restoreCommandState s
  let names ← newDeclNames n
  try elabCommand cmd catch e => restore; throw e
  let newEnv ← getEnv
  let some name := names.find? newEnv.contains
    | restore; throwError "{cmdName}: no theorem '{n.getId}' was added"
  -- the declaration as checked by the kernel; waits for the proof
  let some (.thmInfo v) := newEnv.checked.get.find? name
    | restore; throwError "{cmdName}: '{n.getId}' was not added as a theorem"
  if let some expected := expected? then
    unless v.type == expected do
      restore
      throwError "{cmdName}: the elaborated statement of '{n.getId}' differs from the one the \
        command intended (a syntax handler, instance or notation in scope changed it); \
        the theorem was not added"
  let axs ← collectAxioms name
  -- axioms of the constants of the statement (user term of the `_cnf` commands)
  let mut stmtAxs : NameSet := {}
  for c in v.type.getUsedConstants do
    for a in ← collectAxioms c do stmtAxs := stmtAxs.insert a
  let ownNative (a : Name) : Bool :=
    isNativeAxiomOf name a && !env.contains a && hasNativeAxiomType newEnv.checked.get a
  let bad := axs.filter fun a =>
    a == ``sorryAx || (kernel && (isNativeAxiom a || globalNativeAxioms.contains a)) ||
      !(standardAxioms.contains a || ownNative a || stmtAxs.contains a)
  unless bad.isEmpty do
    restore
    let why := if bad.contains ``sorryAx then
      " (`sorryAx`: the proof was replaced by `sorry`, by an error above, the option \
        `debug.proofAsSorry` or a syntax handler)" else ""
    let mode := if kernel then " in kernel mode (no native-evaluation axiom)" else ""
    throwError "{cmdName}: the proof of '{n.getId}' depends on the axiom(s) {bad.toList}, \
      not allowed{mode}{why}; the theorem was not added"

/-- `elabTheoremChecked cmdName n expected cmd`: elaborate `cmd`, a command
    that declares the theorem `n`, then check that `n` was added as a theorem
    whose declared type is `expected` (`Expr` equality `==`; a declared type
    contains no metavariables). The calling command builds `expected`
    without elaboration (`mkStrLit`, `mkNatLit`, `toExpr`, `mkApp`,
    `mkConst` with fully qualified names) from the file content and the
    numbers it was given (the file content read by the command, the numerals
    as they reach the command's elaborator). So no instance, notation, macro
    or elaborator in scope at the use site can change the statement relative
    to these arguments: if the types differ, or no theorem `n` was added, the
    command state is restored to its state before `cmd`
    (`restoreCommandState`; the theorem is not added) and an error is thrown.

    The guarantee is about the arguments that reach the command's
    elaborator. A user macro on the whole command rewrites the arguments
    before the library sees them, and is outside any check inside the
    command: with a `macro_rules` in scope that rewrites the command
    `schur_lrat x 3 13 "f.lrat"` to `schur_lrat x 3 14 "f.lrat"`, the
    written invocation adds `x : ¬ hasKSchurFreeColoring 3 14`. Such a
    theorem states what its type says; read it with `#check`.

    The comparison is syntactic, not up to definitional equality: the
    statement must be the intended term, not one that reduces to it (a
    numeral `14` whose instance means 13 is definitionally equal to `13`).

    Not covered: a statement part given as a user term (the formula of the
    `_cnf` commands), which is elaborated at the use site by design; and the
    meaning of the constants in `expected` (`parseDimacs`, `CNF.Unsat`, the
    predicates of the showcase commands), whose definitions a reader of the
    statement must still know.

    Proof-side inputs (certificate strings, quoted LRAT actions, cube files,
    leaf certificates, stream paths, the compaction interval) are not
    checked: a changed value can only make the check fail, or make it check
    another certificate for the same statement.

    This is `elabTheoremGuarded` with `some expected`: the axioms of the
    proof are checked as well (no `sorryAx`; standard axioms and the
    command's own native-evaluation axioms only, none of the latter with
    `kernel = true`). -/
def elabTheoremChecked (cmdName : String) (n : Ident) (expected : Expr) (cmd : Syntax)
    (kernel := false) : CommandElabM Unit :=
  elabTheoremGuarded cmdName n (some expected) kernel cmd

/-! ## Commands -/

/-- `lrat_dimacs_def name "text"`: define
    `name : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "text"` for DIMACS
    text given in the command (validated as the file of `lrat_reflect` is),
    then check that the value of the definition is the `Expr`
    `LRATCatcher.parseDimacs (mkStrLit text)` and its type `CNF Nat`, with
    `text` the string that reaches the command. The definition is elaborated
    at the use site, where a syntax handler for the string literal would
    change it (a `def` written out would be changed silently); on a
    mismatch the command state is restored (`restoreCommandState`) and an
    error is thrown. The generators emit it for a formula given as a DIMACS file, so
    that a handler in an imported module cannot change the formula of a
    generated module.

    A handler can also keep the value and change how the definition is
    compiled, which native evaluation of propositions about `name` then
    runs. So the command also requires: a safe, computable definition
    without `implemented_by`, `extern`, `export`, `init`, `builtin_init`, a
    `csimp` rule from or to `name`, or a constant `name._unsafe_rec`
    (`codeReplacements`; such a constant declared before the command counts
    as well), and that the command added no declaration other than `name`
    (a plain `def` of this shape adds only `name`). Attributes and
    constants added by later commands are not seen here
    (`lrat_assert_unsat` checks `codeReplacements` of the base again).
    These checks cover a handler acting on the generated `def`; a file that
    runs its own meta code or installs code replacements on the constants
    of the definition (`parseDimacs`) is outside them (README, section
    "Trust base"). -/
elab "lrat_dimacs_def " n:ident ppSpace s:str : command => do
  let text := s.getString
  validateDimacs "lrat_dimacs_def" text
  let st ← get
  let restore : CommandElabM Unit := restoreCommandState st
  let names ← newDeclNames n
  let constNames (e : Environment) : NameSet :=
    e.checked.get.constants.map₂.foldl (fun acc c _ => acc.insert c) {}
  let before := constNames st.env
  try
    elabCommand (← `(command| def $n : Std.Sat.CNF Nat := LRATCatcher.parseDimacs $s))
  catch e => restore; throw e
  let env ← getEnv
  let name? := names.find? env.contains
  let ok := match name? >>= env.find? with
    | some (.defnInfo v) =>
      v.levelParams.isEmpty &&
      v.type == mkApp (mkConst ``Std.Sat.CNF [.zero]) (mkConst ``Nat) &&
      v.value == mkApp (mkConst ``LRATCatcher.parseDimacs) (mkStrLit text)
    | _ => false
  unless ok do
    restore
    throwError "lrat_dimacs_def: '{n.getId}' was not defined as \
      `LRATCatcher.parseDimacs` of the given text (a syntax handler in scope changed \
      the definition); the definition was not added"
  let some name := name? | restore; throwError "lrat_dimacs_def: '{n.getId}' was not added"
  -- compiled code: native evaluation of a proposition about `name` must run
  -- its definition
  let mut issues : List String := []
  if let some (.defnInfo v) := env.find? name then
    unless v.safety == .safe do issues := issues ++ ["it is not a safe definition"]
  if isNoncomputable env name then issues := issues ++ ["noncomputable"]
  issues := issues ++ codeReplacements env name
  -- declarations: a plain `def` of this shape adds exactly `name` (measured
  -- with `Elab.async` true and false; equation lemmas are added on demand
  -- later)
  let extra := (constNames env).toList.filter fun c => !before.contains c && c != name
  unless extra.isEmpty do issues := issues ++ [s!"the command added the declarations {extra}"]
  unless issues.isEmpty do
    restore
    throwError "lrat_dimacs_def: the definition of '{n.getId}' is not an ordinary \
      definition: {", ".intercalate issues} (a syntax handler in scope changed the command; \
      native evaluation would not run the definition); the definition was not added"

/-- The module that declares the constant `n`: an imported module, or the
    main module for a constant of the current file. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- The candidate owners of the native-evaluation axiom `a`: its owner by
    name (`nativeAxiomOwner?`) and, for a private one, also its public name
    (the auxiliary axiom of a public theorem of a module-system file is
    private). -/
def nativeOwners (a : Name) : List Name :=
  match nativeAxiomOwner? a with
  | some o =>
    let v := extractMacroScopes o
    if isPrivateName v.name then [o, { v with name := privateToUserName v.name }.review]
    else [o]
  | none => []

/-- The value of the theorem `o` mentions the constant `a`, directly or
    through constants named under `o` (auxiliary lemmas `o.…`), at most
    1000 constants visited (in the kernel environment `env`). -/
def theoremMentions (env : Kernel.Environment) (o a : Name) : Bool := Id.run do
  let mut todo := [o]
  let mut seen : NameSet := {}
  for _ in [0:1000] do
    match todo with
    | [] => return false
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      let some v := (env.find? c).bind (·.value? (allowOpaque := true)) | continue
      let used := v.getUsedConstants
      if used.contains a then return true
      todo := todo ++ (used.filter fun d => o.isPrefixOf d && d != o).toList
  return false

/-- `lrat_assert_unsat thm base`: check the existing theorem `thm` (the final
    theorem `base_unsat` of the modules that the generators write, which is
    an ordinary `theorem` there) and add nothing. Fails unless

    * `thm` is a theorem and its type is the `Expr` `Std.Sat.CNF.Unsat Nat base`
      (`cnfUnsatType` of the constant `base`), what `base.Unsat` elaborates
      to without handlers in scope;
    * its axioms (`collectAxioms`) contain no `sorryAx`, and each is one of
      `standardAxioms`, an axiom of `base` (of the constants of its
      definition, a user term of `--base-term`), or a native-evaluation
      axiom: named `<owner>._native.<tactic>.ax_<i>…` (`nativeOwners`, the
      LAST `_native` component, so an owner in a namespace `_native` is
      found), of type `e = true` (`isNativeAxiomType`), declared, as its
      owner theorem, in a module under the root of the module of `thm` (the
      module name of `thm` without its last component: the generated module
      set), and mentioned by the value of its owner (`theoremMentions`);
    * `base` has no `implemented_by`, `extern`, `export`, `init`,
      `builtin_init`, `csimp` rule or `_unsafe_rec` constant
      (`codeReplacements`).

    The native-axiom conditions are a plausibility check, not provenance:
    they read names, types, modules and values, and do not tell a genuine
    native-evaluation axiom from an axiom of this name, type and use
    declared in a module of the set. The check trusts the definitions of
    the constants of `base` as the reader of `base` does, and covers the
    intermediate theorems of the module set only through the axioms of
    `thm`. It is not a sandbox: meta code, axioms and code replacements
    on other constants in the imports or in non-generated files are
    outside it (README, section "Trust base"). -/
elab "lrat_assert_unsat " thm:ident ppSpace base:ident : command => do
  let thmName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thm
  let baseName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo base
  let env ← getEnv
  let some (.thmInfo v) := env.checked.get.find? thmName
    | throwError "lrat_assert_unsat: '{thmName}' is not a theorem"
  let expected := cnfUnsatType (mkConst baseName)
  unless v.type == expected do
    throwError "lrat_assert_unsat: the statement of '{thmName}' is{indentExpr v.type}\n\
      not the `Expr`{indentExpr expected}"
  let reps := codeReplacements env baseName
  unless reps.isEmpty do
    throwError "lrat_assert_unsat: '{baseName}' carries {reps}: native evaluation of \
      propositions about it does not run its definition"
  let baseAxs ← collectAxioms baseName
  let thmMod := moduleOf env thmName
  let root := thmMod.getPrefix
  let inRoot (m : Name) : Bool := if root.isAnonymous then m == thmMod else root.isPrefixOf m
  let kenv := env.checked.get
  let ownedInRoot (a : Name) : Bool :=
    inRoot (moduleOf env a) && hasNativeAxiomType kenv a &&
      (nativeOwners a).any fun o => match kenv.find? o with
        | some (.thmInfo _) => inRoot (moduleOf env o) && theoremMentions kenv o a
        | _ => false
  let axs ← collectAxioms thmName
  let bad := axs.filter fun a =>
    a == ``sorryAx || !(standardAxioms.contains a || baseAxs.contains a || ownedInRoot a)
  unless bad.isEmpty do
    throwError "lrat_assert_unsat: the proof of '{thmName}' depends on the axiom(s) {bad.toList}, \
      not a standard axiom, an axiom of '{baseName}', or a native-evaluation axiom of a \
      theorem of the modules under '{root}'"

/-- Read and validate the DIMACS file of a command invocation. -/
def loadCnf (cnfFile : TSyntax `str) : CommandElabM String := do
  let cnfStr ← readFile' cnfFile.getString
  validateDimacs cnfFile.getString cnfStr
  return cnfStr

/-- Read and parse the LRAT file of a command invocation. -/
def loadLrat (cmdName : String) (lratFile : TSyntax `str) :
    CommandElabM (String × Array IntAction) := do
  let lratStr ← readFile' lratFile.getString
  match parseLRATProof lratStr.toUTF8 with
  | .error e =>
    throwError "{cmdName}: LRAT parse error in '{lratFile.getString}': {e}"
  | .ok proof => return (lratStr, proof)

/-- Emit the kernel-mode theorem `name : cnfTerm.Unsat` with the pre-parsed
    certificate embedded as a `List IntAction` literal. With
    `check? = some cnf` the statement is checked against
    `cnfLiteralUnsatType cnf` (`elabTheoremChecked`); `none` for a user term.
    In both cases the proof may use no native-evaluation axiom
    (`elabTheoremGuarded` with `kernel = true`). -/
def emitKernelTheorem (cmdName : String) (n : Ident) (cnfT : Term) (proof : Array IntAction)
    (check? : Option (CNF Nat) := none) : CommandElabM Unit := do
  let actions := quote proof.toList
  let cmd ← `(command|
    set_option maxRecDepth 1000000 in
    set_option maxHeartbeats 0 in
    theorem $n : Std.Sat.CNF.Unsat ($cnfT : Std.Sat.CNF Nat) :=
      LRATCatcher.checkKernel_sound $cnfT $actions (by decide +kernel))
  elabTheoremGuarded cmdName n (check?.map cnfLiteralUnsatType) (kernel := true) cmd

/-- `lrat_reflect name "f.cnf" "f.lrat"`: import a DIMACS CNF + LRAT certificate
    as `name : (LRATCatcher.parseDimacs «cnf contents»).Unsat`. -/
elab "lrat_reflect " n:ident ppSpace cnfFile:str ppSpace lratFile:str : command => do
  let cnfStr ← loadCnf cnfFile
  let (lratStr, _) ← loadLrat "lrat_reflect" lratFile
  let cnfLit := Syntax.mkStrLit cnfStr
  let lratLit := Syntax.mkStrLit lratStr
  elabTheoremChecked "lrat_reflect" n (dimacsUnsatType cnfStr) (← `(command|
    theorem $n : (LRATCatcher.parseDimacs $cnfLit).Unsat :=
      LRATCatcher.checkLrat_sound $cnfLit $lratLit (by native_decide)))

/-- `lrat_reflect +kernel name "f.cnf" "f.lrat"`: as `lrat_reflect`, but the
    check runs inside the Lean kernel (no compiler trust). The kernel cannot
    evaluate the string parser, so the statement is
    `name : «cnf as a literal term».Unsat`: the parsed CNF is embedded as an
    explicit `CNF Nat` literal (inspect it with `#check`) instead of
    appearing as `parseDimacs «file string»`. -/
elab "lrat_reflect " "+" noWs &"kernel" ppSpace n:ident ppSpace cnfFile:str ppSpace lratFile:str : command => do
  let cnfStr ← loadCnf cnfFile
  let (_, proof) ← loadLrat "lrat_reflect" lratFile
  let cnf := parseDimacs cnfStr
  let cnfT : Term := Syntax.mkCApp ``Std.Sat.CNF.mk #[quote cnf.clauses]
  emitKernelTheorem "lrat_reflect" n cnfT proof (some cnf)

/-- `lrat_reflect_cnf name (cnfTerm) "f.lrat"`: certify a Lean-defined
    `CNF Nat` as UNSAT via an LRAT certificate: `name : cnfTerm.Unsat`.
    The statement is the user's term: if its constants carry
    `implemented_by`, `extern` or a `csimp` rule (written by the user,
    outside the library's control), native evaluation trusts those. -/
elab "lrat_reflect_cnf " n:ident ppSpace "(" cnfTerm:term ")" ppSpace lratFile:str : command => do
  let (lratStr, _) ← loadLrat "lrat_reflect_cnf" lratFile
  let lratLit := Syntax.mkStrLit lratStr
  -- no statement check: the statement is the user's term as elaborated here
  elabTheoremGuarded "lrat_reflect_cnf" n none (kernel := false) (← `(command|
    theorem $n : Std.Sat.CNF.Unsat ($cnfTerm : Std.Sat.CNF Nat) :=
      LRATCatcher.checkLratCnf_sound $cnfTerm $lratLit (by native_decide)))

/-- `lrat_reflect_cnf +kernel name (cnfTerm) "f.lrat"`: as `lrat_reflect_cnf`,
    but the Boolean check is evaluated by the Lean kernel (`decide +kernel`
    on `LRATCatcher.checkKernel`) instead of the compiled evaluator — slower,
    but removes the compiler from the trust base, up to what the constants
    of the user's term carry: their axioms are allowed in every mode
    (`elabTheoremGuarded`), also one of native evaluation that has no
    `_native` name component and is not in `globalNativeAxioms`. -/
elab "lrat_reflect_cnf " "+" noWs &"kernel" ppSpace n:ident ppSpace "(" cnfTerm:term ")" ppSpace lratFile:str : command => do
  let (_, proof) ← loadLrat "lrat_reflect_cnf" lratFile
  -- no statement check: the statement is the user's term
  emitKernelTheorem "lrat_reflect_cnf" n cnfTerm proof

/-! ## Solver invocation (`lrat_decide`) -/

/-- The SAT solver for `lrat_decide` and `lrat_stream`, resolved as
    `bv_decide` does: the `LRATCATCHER_SOLVER` environment variable if set
    and nonempty, else the CaDiCaL binary bundled with the Lean toolchain
    (next to the running executable), else `cadical` on `PATH`. Returns the
    solver, its version string and its flags: `--lrat`. Factoring (bounded
    variable addition, CaDiCaL ≥ 3) needs no flag: the checker has no variable
    bound, so certificates with extension variables are checked like any
    other. -/
def solverAndFlags : IO (String × String × Array String) := do
  let solver ← match (← IO.getEnv "LRATCATCHER_SOLVER").filter (· ≠ "") with
    | some s => pure s
    | none =>
      let bundled := (← IO.appPath).parent.get! / "cadical"
        |>.withExtension System.FilePath.exeExtension
      pure (if ← bundled.pathExists then bundled.toString else "cadical")
  let verOut ← IO.Process.output { cmd := solver, args := #["--version"] }
  let ver := verOut.stdout.trimAscii.toString
  return (solver, ver, #["--lrat"])

/-- Run the SAT solver (see `solverAndFlags`) on `cnfPath` at elaboration
    time, writing an ASCII LRAT certificate to `lratPath`. Expects UNSAT
    (exit code 20). -/
def runSolver (cnfPath lratPath : String) : CommandElabM Unit := do
  let (solver, ver, flags) ← solverAndFlags
  let flags := flags.push "--no-binary"
  logInfo m!"lrat_decide: {solver} {ver}"
  let out ← IO.Process.output {
    cmd := solver
    args := #[cnfPath, lratPath] ++ flags }
  match out.exitCode with
  | 20 => return ()
  | 10 => throwError "lrat_decide: '{cnfPath}' is satisfiable — no refutation exists"
  | c => throwError "lrat_decide: {solver} exited with code {c}\n\
      stderr: {out.stderr}\nstdout: {out.stdout}"

/-- `lrat_decide name "f.cnf"`: run the SAT solver at elaboration time and
    import the resulting certificate, as `lrat_reflect` does:
    `name : (LRATCatcher.parseDimacs «cnf contents»).Unsat`. The certificate is
    not kept on disk — rebuilds re-run the solver. -/
elab "lrat_decide " n:ident ppSpace cnfFile:str : command => do
  let cnfStr ← loadCnf cnfFile
  let tmpDir ← IO.FS.createTempDir
  try
    let lratPath := tmpDir / "proof.lrat"
    runSolver cnfFile.getString lratPath.toString
    let lratStr ← readFile' lratPath.toString
    if let .error e := parseLRATProof lratStr.toUTF8 then
      throwError "lrat_decide: LRAT parse error in solver output: {e}"
    let cnfLit := Syntax.mkStrLit cnfStr
    let lratLit := Syntax.mkStrLit lratStr
    elabTheoremChecked "lrat_decide" n (dimacsUnsatType cnfStr) (← `(command|
      theorem $n : (LRATCatcher.parseDimacs $cnfLit).Unsat :=
        LRATCatcher.checkLrat_sound $cnfLit $lratLit (by native_decide)))
  finally
    IO.FS.removeDirAll tmpDir

/-- `lrat_decide +kernel name "f.cnf"`: as `lrat_decide`, but kernel-mode
    (statement embeds the CNF literal; `decide +kernel`, no compiler trust). -/
elab "lrat_decide " "+" noWs &"kernel" ppSpace n:ident ppSpace cnfFile:str : command => do
  let cnfStr ← loadCnf cnfFile
  let tmpDir ← IO.FS.createTempDir
  try
    let lratPath := tmpDir / "proof.lrat"
    runSolver cnfFile.getString lratPath.toString
    let lratStr ← readFile' lratPath.toString
    match parseLRATProof lratStr.toUTF8 with
    | .error e => throwError "lrat_decide: LRAT parse error in solver output: {e}"
    | .ok proof =>
      let cnf := parseDimacs cnfStr
      let cnfT : Term := Syntax.mkCApp ``Std.Sat.CNF.mk #[quote cnf.clauses]
      emitKernelTheorem "lrat_decide" n cnfT proof (some cnf)
  finally
    IO.FS.removeDirAll tmpDir

end LRATCatcher
