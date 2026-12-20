import LRATCatcher.Stream
import LRATCatcher.Reflect

/-!
  # LRATCatcher.StreamImport — zero-storage streaming import

  Checks an LRAT certificate that is never stored (a file, or a FIFO fed by a
  running solver). `streamAcceptsAt path cnf fuel` (and `streamAcceptsAtC`) is
  defined classically as "some feed passes `checkStreamCnf`"; `path` does not
  occur in the value, and `streamAcceptsAt_sound` gives `cnf.Unsat`. A command
  proves it `true` by one `native_decide`. The implementation runs the `IO`
  term `streamCheck cnf path fuel none` by `unsafeIO`; it reads the stream at
  `path` once and runs the loop `streamLoopM` on its blocks. It returns `true`
  only after an accepting run and otherwise does not return a value (exit
  code 1, or no end). The layer keeps no state. Proved
  (`streamCheck_checkStreamCnf`, `streamCheck_checkStreamCnfC`; for the loop
  `streamLoopM_est`, for every reader and world): if the `IO` term has the
  value `.ok (.ok ())` on some world, some feed passes the pure check.

  Trusted beyond the kernel: the compiler and runtime on pure code; that the
  compiled code computes the value of the `IO` term (compiler and runtime,
  with the reader's primitives interpreted as some state transformer on the
  world token); and the `implemented_by` wiring, i.e. the three-arm match of
  the implementation (`unsafeIO` of `streamCheck` on its own arguments,
  `true` only in the arm `.ok (.ok ())`, no path to `false`). The reader's
  output is not trusted (any blocks form one feed under the existential);
  only its memory safety rests on the runtime. `streamAcceptsAt` and
  `streamAcceptsAtC` are the only `implemented_by` declarations in the
  library's own modules (`StreamAuditTest`); core and Std code reachable from
  the checker contains `implemented_by` and `extern` primitives of its own,
  which belong to the trusted compiler and runtime.

  `lrat_stream_check` (section "Diagnostic command") runs the same reader and
  loop as an ordinary evaluation and reports the reason of a failure as a
  message; it proves nothing.
-/

open Std.Sat Std.Tactic.BVDecide.LRAT
open Std.Tactic.BVDecide.LRAT.Internal

namespace LRATCatcher

/-! ## Fuel-bounded streaming check (pure, verified) -/

/-- Pull action blocks `feed i, feed (i+1), …` and check them against the
    running clause database until one refutes; `false` on fuel exhaustion,
    stream end, or a failed check. -/
def checkStream (feed : Nat → Option (Array IntAction)) : State → Nat → Nat → Bool
  | _, 0, _ => false
  | s, fuel + 1, i =>
    match feed i with
    | none => false
    | some chunk =>
      match runChunk s chunk 0 with
      | some .refuted => true
      | some (.more s') => checkStream feed s' fuel (i + 1)
      | none => false

/-- Soundness for *every* feed and fuel. -/
theorem checkStream_sound (feed : Nat → Option (Array IntAction)) (fuel : Nat) :
    ∀ (s : State) (i : Nat), checkStream feed s fuel i = true → s.toCNF.Unsat := by
  induction fuel with
  | zero => intro s i h; simp [checkStream] at h
  | succ fuel ih =>
    intro s i h
    rw [checkStream] at h
    cases hfeed : feed i with
    | none => simp [hfeed] at h
    | some chunk =>
      simp only [hfeed] at h
      cases hrun : runChunk s chunk 0 with
      | none => simp [hrun] at h
      | some out =>
        simp only [hrun] at h
        cases out with
        | refuted => exact runChunk_refuted_sound hrun
        | more s' => exact runChunk_more_sound hrun (ih s' (i + 1) h)

/-- Streaming check of a `CNF Nat` (entry point used by commands/tests). -/
def checkStreamCnf (cnf : CNF Nat) (feed : Nat → Option (Array IntAction)) (fuel : Nat) : Bool :=
  checkStream feed (.ofCNF cnf) fuel 0

theorem checkStreamCnf_sound (cnf : CNF Nat) (feed : Nat → Option (Array IntAction))
    (fuel : Nat) (h : checkStreamCnf cnf feed fuel = true) : cnf.Unsat := by
  simpa using checkStream_sound feed fuel (.ofCNF cnf) 0 h

/-! ## Compacting streaming check

The clause array of a long run keeps one slot per clause id ever allocated
(deletion only sets slots to `none`), so monolithic RSS grows with the id
space even though almost every clause is deleted. `checkStreamC` compacts the
state every `k` feed blocks: it drops the holes of the clause array, which
gives the same state as serialize, drop the holes (`compactSnapshot`), restore
(`restoreD_compactSnapshot_serialize`), so the positions agree with the step
checks `stepStartC`/`stepMidC` and with `lratcatch-compact-renumber`. The
clause list is preserved exactly (`toCNF_restoreD_compactSnapshot_serialize`),
so soundness composes as before.
The feed must supply ids and hints renumbered to the compacted positions —
untrusted data preparation (`lratcatch-compact-renumber` for files/archives):
a wrong renumbering cannot establish a false refutation; it may make the check
fail, or it may describe another valid deduction, which the check then
accepts. -/

/-- The state handed to the next block: compacted when `k` divides `i` (the
    1-based count of blocks processed so far), unchanged otherwise. `k = 0`
    never compacts. -/
def compactEvery (k i : Nat) (s : State) : State :=
  if k != 0 && i % k == 0 then ⟨s.formula.filter Option.isSome⟩ else s

theorem toCNF_compactEvery (k i : Nat) (s : State) :
    (compactEvery k i s).toCNF = s.toCNF := by
  unfold compactEvery
  split
  · rw [← restoreD_compactSnapshot_serialize]
    exact toCNF_restoreD_compactSnapshot_serialize s
  · rfl

/-- Like `checkStream`, but every `k` blocks the clause database is compacted
    (holes dropped, live clauses shifted down). `k = 0` never compacts. -/
def checkStreamC (feed : Nat → Option (Array IntAction)) (k : Nat) :
    State → Nat → Nat → Bool
  | _, 0, _ => false
  | s, fuel + 1, i =>
    match feed i with
    | none => false
    | some chunk =>
      match runChunk s chunk 0 with
      | some .refuted => true
      | some (.more s') => checkStreamC feed k (compactEvery k (i + 1) s') fuel (i + 1)
      | none => false

theorem checkStreamC_sound (feed : Nat → Option (Array IntAction)) (k : Nat) (fuel : Nat) :
    ∀ (s : State) (i : Nat), checkStreamC feed k s fuel i = true → s.toCNF.Unsat := by
  induction fuel with
  | zero => intro s i h; simp [checkStreamC] at h
  | succ fuel ih =>
    intro s i h
    rw [checkStreamC] at h
    cases hfeed : feed i with
    | none => simp [hfeed] at h
    | some chunk =>
      simp only [hfeed] at h
      cases hrun : runChunk s chunk 0 with
      | none => simp [hrun] at h
      | some out =>
        simp only [hrun] at h
        cases out with
        | refuted => exact runChunk_refuted_sound hrun
        | more s' =>
          have hu := ih (compactEvery k (i + 1) s') (i + 1) h
          rw [toCNF_compactEvery] at hu
          exact runChunk_more_sound hrun hu

/-- Compacting streaming check of a `CNF Nat`. `k` (blocks between
    compactions) is part of the checked statement. -/
def checkStreamCnfC (cnf : CNF Nat) (feed : Nat → Option (Array IntAction))
    (fuel k : Nat) : Bool :=
  checkStreamC feed k (.ofCNF cnf) fuel 0

theorem checkStreamCnfC_sound (cnf : CNF Nat) (feed : Nat → Option (Array IntAction))
    (fuel k : Nat) (h : checkStreamCnfC cnf feed fuel k = true) : cnf.Unsat := by
  simpa using checkStreamC_sound feed k fuel (.ofCNF cnf) 0 h

/-- Fuel for streamed checks: an upper bound on the number of feed blocks
    (2²⁴ blocks of 4096 lines ≈ 7·10¹⁰ certificate lines). Fuel is only a
    termination device, never a trusted quantity. -/
def streamFuel : Nat := 1 <<< 24

/-- Lines (ASCII) or actions (binary) per block of the stream reader.
    `LRATCATCHER_STREAM_BLOCK` overrides (used by tests
    to exercise compaction on small certificates, and it must match the
    block size the compact-renumber tool assumed). The value does not affect
    soundness, since every block is checked: a mismatch cannot establish a
    false refutation; it may make the check fail, or it may describe another
    valid deduction, which the check then accepts. -/
private def blockLines : Nat := 4096

/-! ## One-sided acceptance (stateless)

  `streamAcceptsAt path cnf fuel` is defined logically as
  `decide (∃ feed, checkStreamCnf cnf feed fuel = true)` (classical, so no
  kernel or `decide` evaluation; `path` does not occur in the value), and
  `streamAcceptsAt_sound` turns `true` into `cnf.Unsat` by
  `checkStreamCnf_sound`. Its implementation opens `path`, runs
  `streamLoopM (m := IO) (fun _ => r.next)` on it and returns `true` only if
  the loop returned `.ok ()`. In every other case it does not return a
  value: it exits with code 1, or does not finish (a FIFO that no writer
  opens or whose writer stops sending without closing it, an ASCII stream
  without line ends).
  The loop calls `next` once per index `0, 1, …`; let `feed i` be the block
  returned at index `i` (`none` after the last index read). The theorems
  `streamLoopM_checkStreamCnf`/`streamLoopM_checkStreamCnfC` say that the
  `Id` run of the same loop on `fun i => pure (feed i)` returns `.ok ()` iff
  `checkStreamCnf cnf feed fuel = true` (resp. `checkStreamCnfC`).
  `streamLoopM_est` proves for every reader `next` in `EST ε σ` (`IO` is
  `EST IO.Error IO.RealWorld`) and every world that the value `.ok (.ok ())`
  of the loop yields such a feed; `streamCheck_checkStreamCnf` (resp. `…C`)
  extends this through `Reader.open` and `try`/`catch` to the term the
  implementation runs. Not proved: the compiled code computes the value of
  the `IO` term (compiler and runtime, with the reader's primitives
  interpreted as some state transformer on the world token), and the
  three-arm match of the implementation. The blocks themselves need no
  trust: every sequence of blocks is a feed. `streamAcceptsAtC` is the same
  for the compacting check. The layer keeps no state between evaluations.

  Invariants to audit: no implementation path returns `false`; the
  implementation returns `true` only in the arm `.ok (.ok ())` of `unsafeIO`
  applied to `streamCheck` on its own arguments; every `unsafeIO` argument
  depends on a function argument (a closed `unsafeIO` term may be hoisted
  and run once). Compiler transformations of the `unsafeIO` call are harmless
  for soundness: a duplicated, reordered or hoisted call is another complete
  run that accepts or ends the process, a merged call is one run for two
  equal terms, a deleted call is one whose value no code uses; `true` comes
  only from the accepting arm of a completed run. The implementations are
  `unsafe`, and the compiler does not analyze unsafe declarations for return
  values (`Decl.safe` in `Lean/Compiler/LCNF/Basic.lean`; `.top` summary in
  `Decl.elimDeadBranches`), so rerun the negative tests on each toolchain. -/

/-- An open certificate stream with its per-reader state. -/
private structure Reader where
  h : IO.FS.Handle
  /-- Lines (ASCII) or actions (binary) per block. -/
  bl : Nat
  /-- Format, decided by the first byte: `'a'`/`'d'` = binary LRAT, anything
      else the line-based ASCII format. -/
  isBin : Bool
  /-- Bytes read from `h`; those from `pos` on are not yet consumed (the
      peeked first byte; in binary mode the rest of the last read and a
      partially read action). -/
  buf : IO.Ref ByteArray
  pos : IO.Ref Nat

/-- Open `path` (regular file or FIFO) and decide the format from its first
    byte. The block size is `block?` if given and nonzero, else
    `LRATCATCHER_STREAM_BLOCK` if set to a nonzero number, else `blockLines`.
    The block size does not affect soundness (every block is checked). -/
private def Reader.open (path : String) (block? : Option Nat) : IO Reader := do
  let h ← IO.FS.Handle.mk path .read
  let bl ← match block? with
    | some b => pure (if b == 0 then blockLines else b)
    | none =>
      pure <| match ← IO.getEnv "LRATCATCHER_STREAM_BLOCK" with
        | some s => match s.toNat? with
          | some b => if b == 0 then blockLines else b
          | none => blockLines
        | none => blockLines
  let first ← h.read 1
  let isBin := first.size != 0 && (first[0]! == 'a'.toUInt8 || first[0]! == 'd'.toUInt8)
  let buf ← IO.mkRef first
  let pos ← IO.mkRef 0
  return { h, bl, isBin, buf, pos }

/-- The next block of the stream; `none` at end of stream or on malformed
    data (the reader does not tell the two apart). -/
private def Reader.next (r : Reader) : IO (Option (Array IntAction)) := do
  let h := r.h
  let bl := r.bl
  if r.isBin then
    -- binary mode: a block is `bl` complete actions (or the final partial
    -- run). Actions are parsed one at a time with the core binary parser; a
    -- parse error at the buffer end means a partially read action (read
    -- more), anywhere else malformed data (stop; the collected prefix is
    -- returned and the next call, seeing the same garbage, returns `none`).
    -- The buffer is taken out of the reference (no copy) and parsed from the
    -- cursor `pos`; consumed bytes are dropped only when more is read.
    let mut buf ← r.buf.swap ByteArray.empty
    let mut pos ← r.pos.get
    let mut acts : Array IntAction := #[]
    let mut eof := false
    repeat
      if acts.size ≥ bl then
        break
      if pos < buf.size then
        match Parser.Binary.parseAction ⟨buf, pos⟩ with
        | .success it a =>
          acts := acts.push a
          pos := it.idx
        | .error it _ =>
          if it.idx < buf.size || eof then
            break
          -- partial action: keep only its bytes, then read until they have
          -- at least doubled (or EOF) before parsing it again from its
          -- start, so the reparse work for a long action stays linear in
          -- its size
          buf := buf.extract pos buf.size
          pos := 0
          let goal := 2 * buf.size
          repeat
            let chunk ← h.read 1048576
            if chunk.size == 0 then
              eof := true
              break
            buf := buf ++ chunk
            if buf.size ≥ goal then
              break
      else
        if eof then
          break
        let chunk ← h.read 1048576
        if chunk.size == 0 then
          eof := true
        else
          -- everything before was consumed
          buf := chunk
          pos := 0
    r.buf.set buf
    r.pos.set pos
    if acts.isEmpty then
      return none
    return some (acts.map normalizeAction)
  else
    -- ASCII mode: a block is `bl` complete lines (the peeked byte, if any,
    -- is the start of the first line). Kept as bytes: the peeked byte need
    -- not start a UTF-8 character.
    let pre ← r.buf.swap ByteArray.empty
    let mut buf : String := ""
    let mut got : Nat := 0
    for _ in [0:bl] do
      let line ← h.getLine
      if line.isEmpty then
        break
      buf := buf ++ line
      got := got + 1
    if got == 0 then
      return none
    match parseLRATProof (pre ++ buf.toUTF8) with
    | .ok p => return some (p.map normalizeAction)
    | .error _ => return none

/-- The stream check, generic in the monad: block `i` comes from `next i`,
    and the state handed to block `i + 1` is `compact (i + 1) s'`. Same
    recursion as `checkStream`/`checkStreamC` (on `fuel`, index `i`, state
    `s`); `.ok ()` iff some block refutes, `.error reason` otherwise. The IO
    run (`streamCheck`) and the pure run (`streamLoopM_id_iff`,
    `streamLoopM_id_iffC`) are this one definition. -/
@[specialize]
def streamLoopM {m : Type → Type} [Monad m] (next : Nat → m (Option (Array IntAction)))
    (compact : Nat → State → State) : (i fuel : Nat) → State → m (Except String Unit)
  | _, 0, _ => pure (.error "block counter exhausted")
  | i, fuel + 1, s => do
    match ← next i with
    | none => pure (.error s!"stream ended or block {i} malformed")
    | some chunk =>
      match runChunk s chunk 0 with
      | some .refuted => pure (.ok ())
      | some (.more s') => streamLoopM next compact (i + 1) fuel (compact (i + 1) s')
      | none => pure (.error s!"block {i} rejected by the checker")

/-- The pure run of `streamLoopM` without compaction is `checkStream`. -/
theorem streamLoopM_id_iff (feed : Nat → Option (Array IntAction)) :
    ∀ (fuel i : Nat) (s : State),
      Id.run (streamLoopM (m := Id) (fun i => pure (feed i)) (fun _ s => s) i fuel s)
          = .ok () ↔ checkStream feed s fuel i = true := by
  intro fuel
  induction fuel with
  | zero => intro i s; simp [streamLoopM, checkStream]
  | succ fuel ih =>
    intro i s
    simp only [streamLoopM, checkStream]
    cases feed i with
    | none => simp
    | some chunk =>
      cases hrun : runChunk s chunk 0 with
      | none => simp [hrun]
      | some out =>
        cases out with
        | refuted => simp [hrun]
        | more s' => simpa [hrun] using ih (i + 1) s'

/-- The pure run of `streamLoopM` with `compactEvery k` is `checkStreamC`. -/
theorem streamLoopM_id_iffC (feed : Nat → Option (Array IntAction)) (k : Nat) :
    ∀ (fuel i : Nat) (s : State),
      Id.run (streamLoopM (m := Id) (fun i => pure (feed i)) (compactEvery k) i fuel s)
          = .ok () ↔ checkStreamC feed k s fuel i = true := by
  intro fuel
  induction fuel with
  | zero => intro i s; simp [streamLoopM, checkStreamC]
  | succ fuel ih =>
    intro i s
    simp only [streamLoopM, checkStreamC]
    cases feed i with
    | none => simp
    | some chunk =>
      cases hrun : runChunk s chunk 0 with
      | none => simp [hrun]
      | some out =>
        cases out with
        | refuted => simp [hrun]
        | more s' => simpa [hrun] using ih (i + 1) (compactEvery k (i + 1) s')

theorem streamLoopM_checkStreamCnf (cnf : CNF Nat) (feed : Nat → Option (Array IntAction))
    (fuel : Nat) :
    Id.run (streamLoopM (m := Id) (fun i => pure (feed i)) (fun _ s => s) 0 fuel (.ofCNF cnf))
        = .ok () ↔ checkStreamCnf cnf feed fuel = true :=
  streamLoopM_id_iff feed fuel 0 (.ofCNF cnf)

theorem streamLoopM_checkStreamCnfC (cnf : CNF Nat) (feed : Nat → Option (Array IntAction))
    (fuel k : Nat) :
    Id.run (streamLoopM (m := Id) (fun i => pure (feed i)) (compactEvery k) 0 fuel (.ofCNF cnf))
        = .ok () ↔ checkStreamCnfC cnf feed fuel k = true :=
  streamLoopM_id_iffC feed k fuel 0 (.ofCNF cnf)

/-- The `Id` run of `streamLoopM` from index `i` depends only on the feed at
    indices `≥ i`. -/
theorem streamLoopM_id_congr (f g : Nat → Option (Array IntAction)) (c : Nat → State → State) :
    ∀ fuel i s, (∀ j, i ≤ j → f j = g j) →
      streamLoopM (m := Id) (fun j => pure (f j)) c i fuel s
        = streamLoopM (m := Id) (fun j => pure (g j)) c i fuel s := by
  intro fuel
  induction fuel with
  | zero => intro i s _; rfl
  | succ fuel ih =>
    intro i s h
    simp only [streamLoopM, h i (Nat.le_refl i), pure_bind]
    cases g i with
    | none => rfl
    | some chunk =>
      simp only
      cases runChunk s chunk 0 with
      | none => rfl
      | some out =>
        cases out with
        | refuted => rfl
        | more s' => exact ih (i + 1) _ (fun j hj => h j (Nat.le_of_succ_le hj))

/-! `IO α` is `EIO IO.Error α`, which is `EST IO.Error IO.RealWorld α`, the
  functions from a world token `ST.Internal.Void IO.RealWorld` to `EST.Out` (`.ok a w'`
  or `.error e w'`). The lemmas below are stated for `EST ε σ` and apply to
  `IO` terms by unfolding its instances. -/

private theorem est_bind_apply {ε σ α β : Type} (x : EST ε σ α) (f : α → EST ε σ β)
    (w : ST.Internal.Void σ) :
    (x >>= f) w = (match x w with | .ok a s => f a s | .error e s => .error e s) := rfl

private theorem est_pure_apply {ε σ α : Type} (a : α) (w : ST.Internal.Void σ) :
    (pure a : EST ε σ α) w = .ok a w := rfl

private theorem est_bind_ok {ε σ α β : Type} {x : EST ε σ α} {f : α → EST ε σ β}
    {w w' : ST.Internal.Void σ} {b : β} (h : (x >>= f) w = .ok b w') :
    ∃ a w₁, x w = .ok a w₁ ∧ f a w₁ = .ok b w' := by
  rw [est_bind_apply] at h
  split at h
  · exact ⟨_, _, ‹_›, h⟩
  · cases h

private theorem est_tryCatch_ok {ε σ α : Type} {x : EST ε σ α} {handle : ε → EST ε σ α}
    {w w' : ST.Internal.Void σ} {b : α} (h : (tryCatch x handle) w = .ok b w') :
    x w = .ok b w' ∨ ∃ e w₁, x w = .error e w₁ ∧ handle e w₁ = .ok b w' := by
  change (match x w with | .ok a s => EST.Out.ok a s | .error e s => handle e s) = _ at h
  split at h
  · rename_i a s hx; cases h; exact .inl hx
  · rename_i e s hx; exact .inr ⟨e, s, hx, h⟩

private theorem est_pure_ok {ε σ α : Type} {a b : α} {w w' : ST.Internal.Void σ}
    (h : (pure a : EST ε σ α) w = .ok b w') : a = b := by
  cases h; rfl

/-- For every reader `next` in `EST ε σ`, compaction `c`, start index, fuel,
    state and world: if the loop has the value `.ok (.ok ())`, the `Id` run
    of the same loop accepts on some feed (`feed j` = the block `next j`
    returned in that run). -/
theorem streamLoopM_est {ε σ : Type} (next : Nat → EST ε σ (Option (Array IntAction)))
    (c : Nat → State → State) : ∀ fuel i s (w w' : ST.Internal.Void σ),
      streamLoopM next c i fuel s w = .ok (.ok ()) w' →
      ∃ feed : Nat → Option (Array IntAction),
        Id.run (streamLoopM (m := Id) (fun j => pure (feed j)) c i fuel s) = .ok () := by
  intro fuel
  induction fuel with
  | zero =>
    intro i s w w' h
    simp only [streamLoopM, est_pure_apply] at h
    cases h
  | succ fuel ih =>
    intro i s w w' h
    rw [streamLoopM, est_bind_apply] at h
    cases hn : next i w with
    | error e w₁ => simp only [hn] at h; cases h
    | ok b w₁ =>
      simp only [hn] at h
      cases b with
      | none => simp only [est_pure_apply] at h; cases h
      | some chunk =>
        simp only at h
        cases hrun : runChunk s chunk 0 with
        | none => simp only [hrun, est_pure_apply] at h; cases h
        | some out =>
          cases out with
          | refuted => exact ⟨fun _ => some chunk, by simp [streamLoopM, hrun]⟩
          | more s' =>
            simp only [hrun] at h
            obtain ⟨feed', hf⟩ := ih (i + 1) (c (i + 1) s') w₁ w' h
            refine ⟨fun j => if j = i then some chunk else feed' j, ?_⟩
            simp only [streamLoopM, pure_bind, ↓reduceIte, hrun]
            rw [streamLoopM_id_congr _ feed' c fuel (i + 1) _
              (fun j hj => by simp [Nat.ne_of_gt hj])]
            exact hf

/-- For every reader action `r` and world: if the `IO` loop as `streamCheck`
    runs it (plain) has the value `.ok (.ok ())`, some feed passes
    `checkStreamCnf`. -/
theorem streamLoopM_io_checkStreamCnf (cnf : CNF Nat) (r : IO (Option (Array IntAction)))
    (fuel : Nat) (w w' : ST.Internal.Void IO.RealWorld)
    (h : streamLoopM (fun _ => r) (fun _ s => s) 0 fuel (.ofCNF cnf) w = .ok (.ok ()) w') :
    ∃ feed, checkStreamCnf cnf feed fuel = true := by
  obtain ⟨feed, hf⟩ := streamLoopM_est _ _ fuel 0 _ w w' h
  exact ⟨feed, (streamLoopM_checkStreamCnf cnf feed fuel).1 hf⟩

/-- `streamLoopM_io_checkStreamCnf` for the compacting loop. -/
theorem streamLoopM_io_checkStreamCnfC (cnf : CNF Nat) (r : IO (Option (Array IntAction)))
    (fuel k : Nat) (w w' : ST.Internal.Void IO.RealWorld)
    (h : streamLoopM (fun _ => r) (compactEvery k) 0 fuel (.ofCNF cnf) w = .ok (.ok ()) w') :
    ∃ feed, checkStreamCnfC cnf feed fuel k = true := by
  obtain ⟨feed, hf⟩ := streamLoopM_est _ _ fuel 0 _ w w' h
  exact ⟨feed, (streamLoopM_checkStreamCnfC cnf feed fuel k).1 hf⟩

/-- Check the certificate stream at `path` against `cnf`: plain
    (`k = none`, the check of `checkStreamCnf`) or compacting every `k`
    blocks (`k = some k`, the check of `checkStreamCnfC`). The stream is
    read once. `.ok ()` iff `streamLoopM` accepted; an exception (missing
    file, read error) becomes `.error`. Writes no state. This is the IO
    action the implementations of `streamAcceptsAt`/`streamAcceptsAtC` run;
    public for tests and diagnostics. `block?` overrides the block size (see
    `Reader.open`). -/
def streamCheck (cnf : CNF Nat) (path : String) (fuel : Nat) (k : Option Nat)
    (block? : Option Nat := none) : IO (Except String Unit) := do
  try
    let r ← Reader.open path block?
    match k with
    | none => streamLoopM (fun _ => r.next) (fun _ s => s) 0 fuel (.ofCNF cnf)
    | some k => streamLoopM (fun _ => r.next) (compactEvery k) 0 fuel (.ofCNF cnf)
  catch e => pure (.error (toString e))

/-- If the `IO` term `streamCheck cnf path fuel none` (the one the
    implementation of `streamAcceptsAt` runs) has the value `.ok (.ok ())` on
    some world, some feed passes `checkStreamCnf`. The proof uses no property
    of `Reader.open` or `Reader.next`. -/
theorem streamCheck_checkStreamCnf (cnf : CNF Nat) (path : String) (fuel : Nat)
    (w w' : ST.Internal.Void IO.RealWorld) (h : (streamCheck cnf path fuel none) w = .ok (.ok ()) w') :
    ∃ feed, checkStreamCnf cnf feed fuel = true := by
  unfold streamCheck at h
  rcases est_tryCatch_ok h with hx | ⟨_, _, _, he⟩
  · obtain ⟨_, w₁, _, hl⟩ := est_bind_ok hx
    exact streamLoopM_io_checkStreamCnf cnf _ fuel w₁ w' hl
  · cases est_pure_ok he

/-- `streamCheck_checkStreamCnf` for `streamCheck cnf path fuel (some k)`, the
    term the implementation of `streamAcceptsAtC` runs. -/
theorem streamCheck_checkStreamCnfC (cnf : CNF Nat) (path : String) (fuel k : Nat)
    (w w' : ST.Internal.Void IO.RealWorld) (h : (streamCheck cnf path fuel (some k)) w = .ok (.ok ()) w') :
    ∃ feed, checkStreamCnfC cnf feed fuel k = true := by
  unfold streamCheck at h
  rcases est_tryCatch_ok h with hx | ⟨_, _, _, he⟩
  · obtain ⟨_, w₁, _, hl⟩ := est_bind_ok hx
    exact streamLoopM_io_checkStreamCnfC cnf _ fuel k w₁ w' hl
  · cases est_pure_ok he

/-- Read all blocks of the stream at `path` into an array, with the same
    reader as `streamCheck` (for tests: the pure checks applied to
    `fun i => blocks[i]?` must agree with `streamCheck`). -/
def streamReadBlocks (path : String) (block? : Option Nat := none) :
    IO (Array (Array IntAction)) := do
  let r ← Reader.open path block?
  let mut out := #[]
  repeat
    match ← r.next with
    | none => break
    | some b => out := out.push b
  return out

/-- Print the path and the reason and terminate the process with exit code 1.
    No branch returns a value: both recurse (only reachable if `exit`
    returned), with different arguments so the scrutinee stays live. The
    message depends on the arguments, so the `unsafeIO` argument is not a
    closed term.

    Inside the elaborator `IO.eprintln` goes to a buffer that is lost at
    exit. The message is therefore written by a child process (`sh`) that
    inherits file descriptor 2: with `> f 2>&1` it shares the file offset
    with stdout, so the output Lean flushes at exit comes after the message
    instead of overwriting it (as it did on Linux with a handle opened on
    `/dev/stderr`, which has an offset of its own). If the child cannot be
    run, the message goes to `/dev/stderr` and `IO.eprintln`. -/
@[never_extract]
private unsafe def streamDie (path reason : String) : Bool :=
  match unsafeIO (do
      let msg := s!"lrat-catcher: stream check failed ({path}): {reason}; terminating \
        (run lrat_stream_check for details)"
      let viaChild ← try
          let child ← IO.Process.spawn {
            cmd := "sh", args := #["-c", "printf '%s\\n' \"$1\" >&2", "sh", msg]
            stdin := .null, stdout := .null, stderr := .inherit }
          pure ((← child.wait) == 0)
        catch _ => pure false
      unless viaChild do
        try
          let h ← IO.FS.Handle.mk "/dev/stderr" .append
          h.putStrLn msg
          h.flush
        catch _ => pure ()
        IO.eprintln msg
      (IO.Process.exit 1 : IO Nat)) with
  | .ok n => streamDie path s!"{reason} [{n}]"
  | .error e => streamDie path s!"{reason} [{e}]"

@[never_extract]
private unsafe def streamAcceptsAtImpl (path : String) (cnf : CNF Nat) (fuel : Nat) : Bool :=
  match unsafeIO (streamCheck cnf path fuel none) with
  | .ok (.ok ()) => true
  | .ok (.error e) => streamDie path e
  | .error e => streamDie path (toString e)

@[never_extract]
private unsafe def streamAcceptsAtCImpl (path : String) (cnf : CNF Nat) (fuel k : Nat) : Bool :=
  match unsafeIO (streamCheck cnf path fuel (some k)) with
  | .ok (.ok ()) => true
  | .ok (.error e) => streamDie path e
  | .error e => streamDie path (toString e)

/-- Some feed makes the plain stream check accept `cnf` with `fuel`; `path`
    does not occur in the value. The implementation checks the stream at
    `path` and returns `true` if it is accepted; otherwise it does not return
    a value (exit code 1, or no end); it has no path that returns `false`. -/
@[never_extract, implemented_by streamAcceptsAtImpl]
def streamAcceptsAt (path : String) (cnf : CNF Nat) (fuel : Nat) : Bool :=
  @decide (∃ feed : Nat → Option (Array IntAction), checkStreamCnf cnf feed fuel = true)
    (Classical.propDecidable _)

/-- Some feed makes the compacting stream check accept `cnf` with `fuel` and
    `k`. Implementation as for `streamAcceptsAt`. -/
@[never_extract, implemented_by streamAcceptsAtCImpl]
def streamAcceptsAtC (path : String) (cnf : CNF Nat) (fuel k : Nat) : Bool :=
  @decide (∃ feed : Nat → Option (Array IntAction), checkStreamCnfC cnf feed fuel k = true)
    (Classical.propDecidable _)

theorem streamAcceptsAt_sound (path : String) (cnf : CNF Nat) (fuel : Nat)
    (h : streamAcceptsAt path cnf fuel = true) : cnf.Unsat := by
  unfold streamAcceptsAt at h
  obtain ⟨feed, hf⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact checkStreamCnf_sound cnf feed fuel hf

theorem streamAcceptsAtC_sound (path : String) (cnf : CNF Nat) (fuel k : Nat)
    (h : streamAcceptsAtC path cnf fuel k = true) : cnf.Unsat := by
  unfold streamAcceptsAtC at h
  obtain ⟨feed, hf⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact checkStreamCnfC_sound cnf feed fuel k hf

open Lean Elab Command in
/-- `elabStreamImport n t path k`: elaborate `theorem n : (t).Unsat` from
    `streamAcceptsAt_sound path _ streamFuel` (plain, `k = none`) or
    `streamAcceptsAtC_sound path _ streamFuel k` (compacting every `k`
    blocks) and one `native_decide`, whose evaluation checks the stream at
    `path`; `_` is the formula of the statement, so `t` is elaborated once.
    A failed check terminates the Lean process (exit code 1, the path and
    the reason on stderr); no theorem and no `.olean` result. The command
    code is not trusted: the evaluation returns `true` only after an
    accepting run. No statement check: the statement is the user's term
    `t` as elaborated at the use site (if its constants carry
    `implemented_by`, `extern` or a `csimp` rule, written by the user,
    native evaluation trusts those); `path` and `k` are proof-side. The
    axioms of the proof are checked (`elabTheoremGuarded`). -/
def elabStreamImport (n : Ident) (t : Term) (path : String) (k : Option Nat)
    (cmdName := "lrat_stream_cnf") : CommandElabM Unit := do
  let p := Syntax.mkStrLit path
  match k with
  | none =>
    elabTheoremGuarded cmdName n none (kernel := false) (← `(command|
      set_option Elab.async false in set_option maxHeartbeats 0 in
      theorem $n : ($t : Std.Sat.CNF Nat).Unsat :=
        LRATCatcher.streamAcceptsAt_sound $p _ LRATCatcher.streamFuel (by native_decide)))
  | some k =>
    let kLit := natLitTerm k -- no `OfNat` instance in scope can change `k`
    elabTheoremGuarded cmdName n none (kernel := false) (← `(command|
      set_option Elab.async false in set_option maxHeartbeats 0 in
      theorem $n : ($t : Std.Sat.CNF Nat).Unsat :=
        LRATCatcher.streamAcceptsAtC_sound $p _ LRATCatcher.streamFuel $kLit (by native_decide)))

/-! ## Stream import commands -/

open Lean Elab Command in
/-- `lrat_stream name "f.cnf"`: run the SAT solver at elaboration time and
    check its LRAT output *as it streams* through a FIFO — no certificate
    bytes ever reach the disk. Registers
    `name : (LRATCatcher.parseDimacs «cnf contents»).Unsat`.

    The solver and flags are chosen by `solverAndFlags`, as in
    `lrat_decide`. Rebuilds re-run the solver — the olean carries the theorem
    but no replayable evidence. The theorem is elaborated as in
    `elabStreamImport`, with one `native_decide` on `streamAcceptsAt` whose
    evaluation reads the FIFO `name.fifo` in a temporary directory. The
    solver is started by `sh`, which first opens the FIFO for writing and
    keeps it open until the solver exits, so the reader sees the end of the
    stream also when the solver exits without opening it (a wrong solver or
    flag), and in every case only when the solver exits. If the stream ends without the empty clause (a satisfiable input,
    a failed solver) or a block is rejected, the Lean process terminates
    (exit code 1) and the temporary directory stays. Only in the second case
    can the solver still be running: on Linux it was observed to be killed
    by `SIGPIPE` at once, on macOS to run to its end. -/
elab "lrat_stream " n:ident ppSpace cnfFile:str : command => do
  let cnfStr ← loadCnf cnfFile
  -- binary LRAT (the solver default) is fine here: the reader auto-detects
  -- it, and the FIFO carries 2-3x fewer bytes than with --no-binary
  let (solver, ver, flags) ← solverAndFlags
  logInfo m!"lrat_stream: {solver} {ver}, streaming (zero-storage)"
  let tmpDir ← IO.FS.createTempDir
  try
    let base := (n.getId.toString (escape := false)).map fun c => if c == '/' then '_' else c
    let fifo := tmpDir / s!"{base}.fifo"
    let mkOut ← IO.Process.output { cmd := "mkfifo", args := #[fifo.toString] }
    if mkOut.exitCode != 0 then
      throwError "lrat_stream: mkfifo failed: {mkOut.stderr}"
    -- `sh` holds the write end on descriptor 3 and execs the solver (same
    -- process, so `kill` reaches the solver)
    let child ← IO.Process.spawn {
      cmd := "sh"
      args := #["-c", "exec 3>\"$1\"; shift; exec \"$@\"", "sh", fifo.toString,
        solver, cnfFile.getString, fifo.toString] ++ flags
      stdout := .null
      stderr := .null }
    try
      let cnfLit := Syntax.mkStrLit cnfStr
      let p := Syntax.mkStrLit fifo.toString
      elabTheoremChecked "lrat_stream" n (dimacsUnsatType cnfStr) (← `(command|
        set_option Elab.async false in set_option maxHeartbeats 0 in
        theorem $n : (LRATCatcher.parseDimacs $cnfLit).Unsat :=
          LRATCatcher.streamAcceptsAt_sound $p (LRATCatcher.parseDimacs $cnfLit)
            LRATCatcher.streamFuel (by native_decide)))
    finally
      try child.kill catch _ => pure ()
      let _ ← child.wait
  finally
    IO.FS.removeDirAll tmpDir

open Lean Elab Command in
/-- `lrat_stream_cnf name (t) "path"`: check a pre-arranged certificate
    stream against the CNF given as a *term* `t : CNF Nat`, registering
    `name : (t).Unsat` (`elabStreamImport`). Unlike `lrat_stream`, no solver
    is launched and no FIFO is created: the caller supplies `path` — a
    regular file, or a FIFO that some external process (e.g.
    `zstd -dc cert.lrat.zst > fifo`) is feeding. This is the archive-backed
    streaming entry point used by the nested cover import: certificates stay
    compressed on disk, oleans stay small, and the theorem is replayable as
    long as the archive exists. A failed check terminates the Lean process
    (exit code 1). -/
elab "lrat_stream_cnf " n:ident ppSpace t:term:max ppSpace path:str : command =>
  elabStreamImport n t path.getString none

open Lean Elab Command in
/-- `lrat_stream_cnf_compact name (t) "path" k`: like `lrat_stream_cnf`, but
    the checker compacts its clause database every `k` blocks
    (`checkStreamCnfC`), so the clause array holds the clauses live at the
    last compaction plus those added since (at most `k` blocks) instead of
    one slot per id ever allocated; the reader's input buffers come on top.
    `k = 0` disables compaction. The stream at `path` must be the certificate *pre-renumbered*
    to the compacted positions (`lratcatch-compact-renumber`, same `k` and
    block size); a mismatch cannot establish a false refutation (it may make
    the check fail, or it may describe another valid deduction, which the
    check then accepts). `k` is part of the checked statement. A failed check
    terminates the Lean process (exit code 1). -/
elab "lrat_stream_cnf_compact " n:ident ppSpace t:term:max ppSpace path:str ppSpace k:num : command =>
  elabStreamImport n t path.getString (some k.getNat) "lrat_stream_cnf_compact"

/-! ## Diagnostic command

  A failed import ends the Lean process. `lrat_stream_check` runs the same
  check as an ordinary evaluation (`#eval`, no proof, no axiom, nothing
  added to the environment) and reports the result as a message: the number
  of blocks on success, otherwise the reason and, for a regular file, the
  first failing action found by a second read of the stream. -/

/-- Result of `streamCheckCount`. -/
structure StreamCheckRun where
  /-- The value of the loop (`.ok ()` = accepted), or the text of the
      exception if the stream could not be opened or read. -/
  verdict : Except String Unit
  /-- Blocks the reader returned, the refuting block included. -/
  blocks : Nat
  /-- Actions in these blocks. -/
  actions : Nat
  /-- The loop stopped at a `none` of the reader (end of stream or
      malformed data), not at a rejected block. -/
  atEnd : Bool
  /-- Binary stream that stopped at a `none`: the bytes the reader left
      unparsed, as text (`none`: no bytes left, the stream ended). -/
  binTail : Option String
  /-- Binary format and block size of the reader; `none` if the stream
      could not be opened. -/
  format : Option (Bool × Nat)

/-- After `Reader.next` returned `none` in binary mode: the bytes it left
    unparsed (the core parser's message and the first bytes), or `none` if
    there are none. -/
private def Reader.binTail (r : Reader) : IO (Option String) := do
  let buf ← r.buf.get
  let pos ← r.pos.get
  if pos < buf.size then
    let msg := match Parser.Binary.parseAction ⟨buf, pos⟩ with
      | .error _ e => toString e
      | .success .. => "parsed on the second try"
    let shown := (buf.extract pos (min buf.size (pos + 8))).toList.map fun b =>
      let s := String.ofList (Nat.toDigits 16 b.toNat)
      if s.length < 2 then "0" ++ s else s
    return some s!"{buf.size - pos} bytes do not parse as a binary action \
      ({msg}); first bytes: {" ".intercalate shown}"
  return none

/-- The check of `streamCheck` with a count of the blocks read: the same
    reader (`Reader.open`, `Reader.next`), the same loop `streamLoopM` in
    `IO` and the same compaction; the reader action is wrapped to count the
    blocks and actions it returns and to note a `none`. By construction its
    verdict is the one `streamCheck` computes on the same stream (not
    proved; compared on test streams in `StreamCheckCmdTest`). No theorem
    and no import command uses it. -/
def streamCheckCount (cnf : CNF Nat) (path : String) (fuel : Nat) (k : Option Nat)
    (block? : Option Nat := none) : IO StreamCheckRun := do
  let n ← IO.mkRef 0
  let nActs ← IO.mkRef 0
  let atEnd ← IO.mkRef false
  let tail ← IO.mkRef (none : Option String)
  let fmt ← IO.mkRef (none : Option (Bool × Nat))
  let verdict ← try
      let r ← Reader.open path block?
      fmt.set (some (r.isBin, r.bl))
      let next : Nat → IO (Option (Array IntAction)) := fun _ => do
        let b ← r.next
        match b with
        | some a =>
          n.modify (· + 1)
          nActs.modify (· + a.size)
        | none => atEnd.set true
        return b
      let v ← match k with
        | none => streamLoopM next (fun _ s => s) 0 fuel (.ofCNF cnf)
        | some k => streamLoopM next (compactEvery k) 0 fuel (.ofCNF cnf)
      if r.isBin && (← atEnd.get) then
        tail.set (← r.binTail)
      pure v
    catch e => pure (.error (toString e))
  return { verdict, blocks := ← n.get, actions := ← nActs.get, atEnd := ← atEnd.get,
           binTail := ← tail.get, format := ← fmt.get }

/-- An action as text: kind, clause id, literals, hints. -/
private def showAction : IntAction → String
  | .addEmpty id hints => s!"empty clause {id}, hints {hints.toList}"
  | .addRup id c hints => s!"RUP addition of clause {id}: literals {c.toList}, hints {hints.toList}"
  | .addRat id c p hints rat =>
    let piv : Int := if p.2 then p.1 else -(p.1 : Int)
    s!"RAT addition of clause {id}: literals {c.toList}, pivot {piv}, hints {hints.toList}, \
      RAT hints {rat.toList.map fun (i, h) => s!"{i}: {h.toList}"}"
  | .del ids => s!"deletion of {ids.toList}"

/-- A line of the stream for a message: UTF-8 text without the line end,
    at most 80 characters. -/
private def showLine (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s =>
    let t := s.trimAsciiEnd.toString
    if t.length > 80 then (t.take 80).toString ++ "…" else t
  | none => "(not UTF-8)"

/-- The next `bl` lines of an ASCII stream as bytes, the peeked first byte
    in front of the first line (as in `Reader.next`); fewer at the end. -/
private def Reader.nextLines (r : Reader) : IO (Array ByteArray) := do
  let pre ← r.buf.swap ByteArray.empty
  let mut out : Array ByteArray := #[]
  for _ in [0:r.bl] do
    let line ← r.h.getLine
    if line.isEmpty then
      break
    out := out.push (if out.isEmpty then pre ++ line.toUTF8 else line.toUTF8)
  return out

/-- Skip `n` lines of an ASCII stream without parsing them (the lines of
    `n / bl` blocks of `Reader.next`); the peeked first byte belongs to the
    first of them. -/
private def Reader.skipLines (r : Reader) (n : Nat) : IO Unit := do
  if n == 0 then
    return
  r.buf.set ByteArray.empty
  for _ in [0:n] do
    if (← r.h.getLine).isEmpty then
      break

/-- A block of the second read: its actions, each with its line (ASCII,
    when each line parses on its own to the same actions), the end of the
    stream, or malformed data. -/
private inductive DiagBlock where
  | acts (a : Array (IntAction × Option Nat))
  | ended
  | malformed (msg : String)

/-- Block `j` of the second read. ASCII: the same lines as `Reader.next`
    reads, parsed as one block as there, and line by line for the line
    numbers and the first line that does not parse. Binary: `Reader.next`;
    after `none`, the bytes it left unparsed. -/
private def Reader.diagBlock (r : Reader) (j : Nat) : IO DiagBlock := do
  if r.isBin then
    match ← r.next with
    | some b => return .acts (b.map (·, none))
    | none =>
      match ← r.binTail with
      | some msg => return .malformed msg
      | none => return .ended
  let lines ← r.nextLines
  if lines.isEmpty then
    return .ended
  let first := j * r.bl + 1
  match parseLRATProof (lines.foldl (· ++ ·) ByteArray.empty) with
  | .ok p =>
    let p := p.map normalizeAction
    let mut out : Array (IntAction × Option Nat) := #[]
    let mut ok := true
    for h : i in [0:lines.size] do
      match Parser.Text.parseActions.run lines[i] with
      | .ok as => out := out ++ as.map fun a => (normalizeAction a, some (first + i))
      | .error _ => ok := false
    if ok && out.map (·.1) == p then
      return .acts out
    return .acts (p.map (·, none))
  | .error e =>
    for h : i in [0:lines.size] do
      if let .error le := Parser.Text.parseActions.run lines[i] then
        return .malformed s!"line {first + i} does not parse ({le}): {showLine lines[i]}"
    return .malformed s!"lines {first} to {first + lines.size - 1} do not parse: {e}"

/-- The first addition of the block `b` whose clause id is not the position
    the checker gives the clause, when the checker holds `size` clause slots
    before `b` and every action of `b` passes: `(index, id, position)`.
    Reads `b` only (no checker state). -/
private def idMismatch (b : Array IntAction) (size : Nat) : Option (Nat × Nat × Nat) :=
  go 0 (size + 1)
where
  go (i pos : Nat) : Option (Nat × Nat × Nat) :=
    if h : i < b.size then
      match b[i] with
      | .del _ => go (i + 1) pos
      | .addEmpty id _ => if id != pos then some (i, id, pos) else go (i + 1) pos
      | .addRup id _ _ | .addRat id _ _ _ _ =>
        if id != pos then some (i, id, pos) else go (i + 1) (pos + 1)
    else none
  termination_by b.size - i

/-- The position of action `i` of block `j` in a message (`g`: its number in
    the stream, from 1). -/
private def posText (isBin : Bool) (j i g : Nat) (line? : Option Nat) : String :=
  match line? with
  | some l => s!"block {j}, action {i} (line {l})"
  | none => if isBin then s!"block {j}, action {i} (action {g} of the stream)"
            else s!"block {j}, action {i}"

/-- Replay `n` blocks of the second read from block `j` on, each with
    `runChunk` on the whole block and the compaction of the loop, as
    `streamLoopM` does; the state is an owned argument of a tail call.
    Returns the state before block `j + n`, the number of actions read and
    the first clause-id mismatch (block, text); `none` if a block is missing
    or does not pass (the stream changed between the reads). -/
private def Reader.replay (r : Reader) (compact : Nat → State → State) :
    (n j nBefore : Nat) → Option (Nat × String) → State →
      IO (Option (State × Nat × Option (Nat × String)))
  | 0, _, nBefore, mism, s => pure (some (s, nBefore, mism))
  | n + 1, j, nBefore, mism, s => do
    match ← r.next with
    | none => pure none
    | some b =>
      let mism := match mism with
        | some m => some m
        | none => (idMismatch b s.formula.size).map fun (i, id, p) =>
          (j, s!"{posText r.isBin j i (nBefore + i + 1) none}: clause id {id}, position {p}")
      match runChunk s b 0 with
      | some (.more s') =>
        r.replay compact n (j + 1) (nBefore + b.size) mism (compact (j + 1) s')
      | _ => pure none

/-- Step through `acts` from index `i` with `step`, the state an owned
    argument of a tail call: `some (i, true)` if action `i` fails its check,
    `some (i, false)` if it derives the empty clause, `none` if all pass. -/
private def firstFailing (acts : Array IntAction) (i : Nat) (s : State) : Option (Nat × Bool) :=
  if h : i < acts.size then
    match step s acts[i] with
    | some (.more s') => firstFailing acts (i + 1) s'
    | some .refuted => some (i, false)
    | none => some (i, true)
  else none
termination_by acts.size - i

/-- `the stream ended …` for a stream that ended after `blocks` blocks with
    `actions` actions. -/
private def endedText (blocks actions : Nat) : String :=
  if blocks == 0 then "the stream ended before block 0 (no data)"
  else s!"the stream ended after block {blocks - 1} ({actions} actions) without the empty clause"

/-- The diagnosis after a failed check (`run`, from `streamCheckCount`) of
    the stream at `path`, a regular file, by a second read with the same
    reader. Its cost is at most about one more pass over the stream up to
    the failing block:
    * the loop stopped at a `none` (end of stream or malformed data): no
      replay of the checker; a binary stream is reported from `run`; an
      ASCII stream is read again without parsing up to block `run.blocks`,
      whose lines are then parsed one by one (end of stream, or the first
      line that does not parse);
    * a block was rejected: the blocks before it are replayed with
      `runChunk` and the compaction of `k`, as the loop does, and only the
      rejected block action by action with `step` (its lines parsed one by
      one for the line numbers): the first failing action (block and action
      index from 0, line from 1 for ASCII, the action).
    Also reports the first addition whose clause id is not the position the
    checker gives the clause (its count of clause slots plus 1).
    Diagnostic only. -/
def streamDiagnose (cnf : CNF Nat) (path : String) (k : Option Nat) (run : StreamCheckRun)
    (block? : Option Nat := none) : IO (Array String) := do
  let changed := "the second read differs from the first (the stream changed)"
  if run.atEnd then
    if run.format.map (·.1) == some true then
      return #[match run.binTail with
        | some msg => s!"block {run.blocks} is malformed: {msg}"
        | none => endedText run.blocks run.actions]
    let r ← Reader.open path block?
    r.skipLines (run.blocks * r.bl)
    match ← r.diagBlock run.blocks with
    | .ended => return #[endedText run.blocks run.actions]
    | .malformed msg => return #[s!"block {run.blocks} is malformed: {msg}"]
    | .acts _ => return #[changed]
  if run.blocks == 0 then
    return #[]
  let r ← Reader.open path block?
  let compact : Nat → State → State := match k with
    | none => fun _ s => s
    | some k => compactEvery k
  let j := run.blocks - 1
  let some (s, nBefore, mism) ← r.replay compact j 0 0 none (.ofCNF cnf)
    | return #[changed]
  let acts ← match ← r.diagBlock j with
    | .acts a => pure a
    | _ => return #[changed]
  let size := s.formula.size
  let plain := acts.map (·.1)
  let some (i, true) := firstFailing plain 0 s
    | return #[changed]
  let pos (i : Nat) := posText r.isBin j i (nBefore + i + 1) (acts[i]?.bind (·.2))
  let mut out := #[s!"first failing action: {pos i}: {showAction plain[i]!}"]
  let mism := match mism with
    | some m => some m
    | none => match idMismatch plain size with
      | some (i', id, p) => if i' ≤ i then some (j, s!"{pos i'}: clause id {id}, position {p}") else none
      | none => none
  if let some (jm, m) := mism then
    out := out.push s!"first clause id that is not the checker's position: {m}"
    if let some kk := k then
      if kk != 0 && jm ≥ kk then
        out := out.push s!"the certificate looks not renumbered for k = {kk} and block size {r.bl} \
          (lratcatch-compact-renumber)"
  return out

/-- `1 block`, `n blocks`. -/
private def nBlocks (n : Nat) : String :=
  if n == 1 then "1 block" else s!"{n} blocks"

open Lean Elab Command in
/-- The report of `lrat_stream_check`: run `streamCheckCount` with
    `streamFuel` and log `accepted: N blocks` as information, or the reason
    (the one a failed import prints before it ends the process) and the
    lines of `streamDiagnose` as an error. Adds nothing to the
    environment. -/
def streamCheckReport (cmd : String) (cnf : CNF Nat) (path : String) (k : Option Nat) :
    CommandElabM Unit := do
  let run ← streamCheckCount cnf path streamFuel k
  let fmt := match run.format with
    | some (true, bl) => s!"binary, {bl} actions per block"
    | some (false, bl) => s!"ASCII, {bl} lines per block"
    | none => "not opened"
  let fmt := match k with
    | some kk => s!"{fmt}, compaction every {nBlocks kk}"
    | none => fmt
  match run.verdict with
  | .ok () =>
    logInfo m!"{cmd} ({path}): accepted: {nBlocks run.blocks} ({fmt})"
  | .error e =>
    let diag : IO (Array String) := do
      if run.format.isNone then
        return #[]
      -- a binary stream that ended is reported from the first read
      if run.atEnd && run.format.map (·.1) == some true then
        return ← streamDiagnose cnf path k run
      let regular ← try pure ((← System.FilePath.metadata path).type == .file)
        catch _ => pure false
      if !regular then
        return #[s!"no second read: '{path}' is not a regular file (a FIFO can be read once)"]
      try streamDiagnose cnf path k run
      catch ex => pure #[s!"second read failed: {ex}"]
    let details ← diag
    let details := if run.format.isSome then #[s!"reader: {fmt}, {nBlocks run.blocks} read"] ++ details
      else details
    logError m!"{cmd}: stream check failed ({path}): {e}{String.join (details.toList.map ("\n" ++ ·))}"

/-- `lrat_stream_check (t) "path"`: DIAGNOSTIC ONLY, proves nothing. Checks
    the certificate stream at `path` against `t : CNF Nat` with the same
    reader and the same loop `streamLoopM` as `lrat_stream_cnf`
    (`streamCheckCount`), but as an ordinary evaluation (`#eval`; `t` is
    evaluated by compiled code, as by `native_decide`): no theorem, no
    axiom, nothing is added to the environment, and the Lean process is not
    ended. On success it reports `accepted: N blocks` (N = blocks read, the
    refuting one included) as information; on failure it reports, as an
    error at the command, the reason that a failed import prints before it
    ends the process, and for a regular file the result of a second read
    (`streamDiagnose`): the first failing action (block and action index
    from 0, line for ASCII, kind, clause id, literals, hints), or the end of
    the stream, or the malformed data. It reads the stream: a FIFO is
    consumed (use the command on a file, or feed the FIFO again), and a FIFO
    that no writer opens blocks it. The block size is that of the import
    (`LRATCATCHER_STREAM_BLOCK`). -/
macro "lrat_stream_check " t:term:max ppSpace p:str : command =>
  `(#eval LRATCatcher.streamCheckReport "lrat_stream_check" ($t : Std.Sat.CNF Nat) $p none)

/-- `lrat_stream_check_compact (t) "path" k`: `lrat_stream_check` for the
    check of `lrat_stream_cnf_compact` (compaction every `k` blocks). When
    the first clause id that differs from the checker's position comes
    after the first compaction, it says that the certificate looks not
    renumbered for `k` and the block size. Diagnostic only, proves
    nothing. -/
macro "lrat_stream_check_compact " t:term:max ppSpace p:str ppSpace k:num : command =>
  `(#eval LRATCatcher.streamCheckReport "lrat_stream_check_compact" ($t : Std.Sat.CNF Nat) $p
      (some $(natLitTerm k.getNat)))

open Lean Elab Command in
/-- `lrat_stream_check_file "base.cnf" "path" [k]`: `lrat_stream_check`
    (or `lrat_stream_check_compact` with `k`) for the formula
    `parseDimacs` of the DIMACS file `base.cnf` (validated as by the
    import commands). No term is evaluated. Diagnostic only, proves
    nothing. -/
elab "lrat_stream_check_file " cnfFile:str ppSpace p:str k:(ppSpace num)? : command => do
  let cnfStr ← loadCnf cnfFile
  streamCheckReport "lrat_stream_check_file" (parseDimacs cnfStr) p.getString (k.map (·.getNat))

end LRATCatcher
