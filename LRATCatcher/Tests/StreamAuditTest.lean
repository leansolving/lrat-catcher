import LRATCatcher

/-!
  StreamAuditTest — an audit of the environment of the whole library
  (`import LRATCatcher`) for the stream layer. The audited constants are
  selected by MODULE: every constant declared in a module whose name has root
  `LRATCatcher`, except the modules under `LRATCatcher.Tests` (and this
  module, whose constants are not imported), whatever namespace the constant
  is declared in. The audit flags:

  1. `opaque` constants;
  2. global references: a constant whose type, without going under binders,
     unfolds to `ST.Ref _ _` (`IO.Ref _`). This is the rule that separates a
     global (a constant that IS a reference, shared by every use; forbidden)
     from a function or a structure field that takes or returns a reference
     (`Reader.buf : Reader → IO.Ref ByteArray`, `IO.mkRef : α → BaseIO
     (IO.Ref α)`; the type is a `∀`, so every reference comes from a call
     and belongs to its caller; allowed);
  3. `initialize`d constants (`hasInitAttr`);
  4. `@[extern]` constants (`isExtern`), `@[export]` constants
     (`getExportNameFor?`) and `@[csimp]` theorems (`hasCSimpAttribute`);
  5. `@[implemented_by]`: the library must have exactly `streamAcceptsAt`
     and `streamAcceptsAtC` (not counting the attribute Lean generates on
     `T.ctorIdx` of an inductive type `T`).

  Scope: the library's own modules. Core and Std code reachable from the
  checker contains `implemented_by` and `extern` primitives of its own (for
  example `String.hash`, `panicCore`, platform queries such as
  `System.Platform.getNumBits`); they belong to the trusted compiler and
  runtime and are not audited here.

  As a secondary check, the declarations of the earlier stream APIs (the
  opaque feed and the verified slot) must be absent, also as private names.

  Positive control: the same audit function, applied to the constants of this
  module, must flag each constant of the `Control` namespace below, one per
  category, and `streamAuditCtlOutside`, an opaque constant declared outside
  any namespace; it must not flag the structure field, the constructor and
  the functions that take or return a reference. Private names are compared
  by their user name (`privateToUserName`).
-/

open Lean Meta

set_option Elab.async false

namespace LRATCatcher.Tests.StreamAuditTest

/-- Findings of the audit, as user names. -/
structure Findings where
  opaques : Array Name := #[]
  refs : Array Name := #[]
  inits : Array Name := #[]
  externs : Array Name := #[]
  exports : Array Name := #[]
  csimps : Array Name := #[]
  implBy : List (Name × Name) := []
  count : Nat := 0

/-- Is `c` a library constant: declared in a module with root `LRATCatcher`
    outside `LRATCatcher.Tests`. Constants of the current module have no
    module index and are not library constants. -/
def inLibrary (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m.getRoot == `LRATCatcher && !(`LRATCatcher.Tests).isPrefixOf m

/-- Is `c` declared in the current module. -/
def inCurrentModule (env : Environment) (c : Name) : Bool :=
  (env.getModuleIdxFor? c).isNone

/-- Audit the constants selected by `sel`. -/
def audit (sel : Environment → Name → Bool) : MetaM Findings := do
  let env ← getEnv
  let user (n : Name) : Name := privateToUserName n
  let mut f : Findings := {}
  let mut implBy : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    unless sel env n do continue
    let u := user n
    f := { f with count := f.count + 1 }
    if let .opaqueInfo _ := ci then
      f := { f with opaques := f.opaques.push u }
    -- the type itself (not under binders) unfolds to `ST.Ref _ _`
    if (← whnf ci.type).isAppOf ``ST.Ref then
      f := { f with refs := f.refs.push u }
    if hasInitAttr env n then
      f := { f with inits := f.inits.push u }
    if isExtern env n then
      f := { f with externs := f.externs.push u }
    if (getExportNameFor? env n).isSome then
      f := { f with exports := f.exports.push u }
    if Compiler.hasCSimpAttribute env n then
      f := { f with csimps := f.csimps.push u }
    if let some impl := Compiler.getImplementedBy? env n then
      -- skip the attribute Lean itself puts on the constructor index of an
      -- inductive type `T`: `T.ctorIdx` implemented by `T.ctorIdx._impl`
      let auto := match n with
        | .str t "ctorIdx" =>
          impl == n.str "_impl" && (env.find? t matches some (.inductInfo _))
        | _ => false
      unless auto do
        implBy := implBy.push (u, user impl)
  let implL := implBy.toList.mergeSort (fun a b => a.1.toString ≤ b.1.toString)
  return { f with implBy := implL }

end LRATCatcher.Tests.StreamAuditTest

/-! ## Positive control -/

/-- Declared outside any namespace: selected by its module, flagged as opaque. -/
opaque streamAuditCtlOutside : Nat → Nat

namespace LRATCatcher.Tests.StreamAuditTest.Control
opaque ctlFn : Nat → Nat
initialize ctlRef : IO.Ref Nat ← IO.mkRef 0
def ctlImpl (n : Nat) : Nat := n
@[implemented_by ctlImpl] def ctlFoo (n : Nat) : Nat := n
@[extern "lean_stream_audit_ctl_ext"] def ctlExt (n : Nat) : Nat := n
@[export lean_stream_audit_ctl_exp] def ctlExp (n : Nat) : Nat := n
def ctlSlow (n : Nat) : Nat := n + 0
def ctlFast (n : Nat) : Nat := n
@[csimp] theorem ctlSlow_eq : @ctlSlow = @ctlFast := by
  funext n; simp [ctlSlow, ctlFast]
/-- Allowed: a structure with a reference field (a per-value reference). -/
structure CtlReader where
  r : IO.Ref Nat
/-- Allowed: a function returning a fresh reference. -/
def ctlMk : BaseIO CtlReader := do return { r := ← IO.mkRef 0 }
/-- Allowed: a function taking a reference. -/
def ctlUse (r : IO.Ref Nat) : BaseIO Nat := r.get
end LRATCatcher.Tests.StreamAuditTest.Control

namespace LRATCatcher.Tests.StreamAuditTest

run_meta do
  let f ← audit inCurrentModule
  let c := `LRATCatcher.Tests.StreamAuditTest.Control
  let expectOpaque := [`streamAuditCtlOutside, c ++ `ctlFn, c ++ `ctlRef]
  for n in expectOpaque do
    unless f.opaques.contains n do throwError "control: opaque {n} not flagged: {f.opaques}"
  unless f.refs.contains (c ++ `ctlRef) do
    throwError "control: global IO.Ref not flagged: {f.refs}"
  for n in [c ++ `CtlReader.r, c ++ `CtlReader.mk, c ++ `ctlMk, c ++ `ctlUse] do
    unless (← getEnv).contains n do throwError "control: {n} missing"
    if f.refs.contains n then
      throwError "control: {n} takes or returns a reference but was flagged as a global"
  unless f.inits.contains (c ++ `ctlRef) do
    throwError "control: initialize not flagged: {f.inits}"
  unless f.externs.contains (c ++ `ctlExt) do
    throwError "control: extern not flagged: {f.externs}"
  unless f.exports.contains (c ++ `ctlExp) do
    throwError "control: export not flagged: {f.exports}"
  unless f.csimps.contains (c ++ `ctlSlow_eq) do
    throwError "control: csimp not flagged: {f.csimps}"
  unless f.implBy == [(c ++ `ctlFoo, c ++ `ctlImpl)] do
    throwError "control: implemented_by not flagged: {f.implBy}"
  logInfo m!"control flagged: opaque {f.opaques}, global IO.Ref {f.refs}, \
    initialize {f.inits}, extern {f.externs}, export {f.exports}, csimp {f.csimps}, \
    implemented_by {f.implBy}; not flagged as global: CtlReader.r, CtlReader.mk, ctlMk, ctlUse"

/-! ## The library -/

run_meta do
  let env ← getEnv
  let user (n : Name) : Name := privateToUserName n
  let f ← audit inLibrary
  unless f.opaques.isEmpty do throwError "opaque constants in the library: {f.opaques}"
  unless f.refs.isEmpty do throwError "global IO.Ref constants in the library: {f.refs}"
  unless f.inits.isEmpty do throwError "initialize in the library: {f.inits}"
  unless f.externs.isEmpty do throwError "extern in the library: {f.externs}"
  unless f.exports.isEmpty do throwError "export in the library: {f.exports}"
  unless f.csimps.isEmpty do throwError "csimp in the library: {f.csimps}"
  let expected : List (Name × Name) :=
    [(`LRATCatcher.streamAcceptsAt, `LRATCatcher.streamAcceptsAtImpl),
     (`LRATCatcher.streamAcceptsAtC, `LRATCatcher.streamAcceptsAtCImpl)]
  unless f.implBy == expected do
    throwError "implemented_by in the library: {f.implBy}, expected {expected}"
  -- secondary: the earlier stream APIs are absent
  let deleted : List Name :=
    [`LRATCatcher.certFeed, `LRATCatcher.certFeedImpl, `LRATCatcher.FeedTy,
     `LRATCatcher.streamReset, `LRATCatcher.withStreamFeed,
     `LRATCatcher.elabNativeStreamTheorem, `LRATCatcher.streamHandle,
     `LRATCatcher.streamPathOverride, `LRATCatcher.streamBlockIdx,
     `LRATCatcher.streamLeftover, `LRATCatcher.streamIsBinary,
     `LRATCatcher.verifiedSlot, `LRATCatcher.streamVerified,
     `LRATCatcher.streamForget, `LRATCatcher.streamHasVerified,
     `LRATCatcher.streamRun, `LRATCatcher.streamAccepts, `LRATCatcher.streamAcceptsC,
     `LRATCatcher.streamAcceptsImpl, `LRATCatcher.streamAcceptsCImpl,
     `LRATCatcher.streamAccepts_sound, `LRATCatcher.streamAcceptsC_sound]
  for (n, _) in env.constants.toList do
    if deleted.contains (user n) then
      throwError "deleted declaration present: {n}"
  logInfo m!"audit passed: {f.count} constants in the library modules, none opaque, \
    no global IO.Ref, no initialize/extern/export/csimp, implemented_by: {f.implBy}"

end LRATCatcher.Tests.StreamAuditTest
