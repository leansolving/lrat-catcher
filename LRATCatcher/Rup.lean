import Std.Sat.CNF

/-!
  # LRATCatcher.Rup — RUP-only kernel checker over a static clause table

  A second kernel-mode checker next to `LRATCatcher.Kernel` (which stays the
  checker for certificates with RAT steps). It is used by the commands
  `lrat_reflect +rup` and `lrat_reflect_cnf +rup` (`LRATCatcher/RupCmd.lean`).

  Every clause of the run (input clauses, then the added clauses in order) has a fixed slot;
  the emitter (untrusted) renumbers the certificate and drops deletions, which is sound for
  RUP steps. A clause is a pair of bitmasks `(P, N)` (positive and negative atoms), the
  partial assignment a pair `(T, F)` (true and false atoms). The table is a Braun-indexed
  binary tree given as a literal term. Each hint carries the atom it makes true or false, so
  the unit check is a comparison with `2 ^ u`.

  The steps can be checked in chunks, each a separate kernel-checked theorem
  about `stepsM`, composed by `stepsM_append_of`. The end results are
  `unsat_of_parts` (about a list of literal lists; `unsat_of_input` is the
  form the commands use), `cnf_unsat_of` (its
  `CNF.mk (cls.map ofLiterals).toArray` form) and `unsat_of_literals`
  (about an arbitrary `f : CNF Nat`, through `litLists f`).
-/

namespace LRATCatcher.Rup

/-- Braun-indexed tree: position 0 at the root, `2j+1` at `j` in the left subtree,
    `2j+2` at `j` in the right subtree. -/
inductive MTree where
  | leaf
  | node (l : MTree) (p n : Nat) (r : MTree)

def MTree.get : MTree → Nat → Option (Nat × Nat)
  | .leaf, _ => none
  | .node l p n r, k =>
    if k = 0 then some (p, n) else if k % 2 = 1 then l.get (k / 2) else r.get (k / 2 - 1)

/-- Result of one hint. -/
inductive R where
  | conflict
  | next (T F : Nat)
  | fail

/-- Hint clause `(P, N)` under `(T, F)`, with `u` the atom it is claimed to set. -/
def hintStep (P N T F u : Nat) : R :=
  if P ^^^ (P &&& F) = 0 then
    if N ^^^ (N &&& T) = 0 then .conflict
    else if N ^^^ (N &&& T) = 2 ^ u then .next T (F ||| 2 ^ u) else .fail
  else if N ^^^ (N &&& T) = 0 ∧ P ^^^ (P &&& F) = 2 ^ u then .next (T ||| 2 ^ u) F else .fail

/-- Unit propagation along `(slot, atom)` hints with slots `< bound`; `true` iff conflict. -/
def rupM (t : MTree) (bound : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | _, _, [] => false
  | T, F, (h, u) :: hs =>
    if h < bound then
      match t.get h with
      | none => false
      | some (P, N) =>
        match hintStep P N T F u with
        | .conflict => true
        | .next T' F' => rupM t bound T' F' hs
        | .fail => false
    else false

/-- The clauses in slots `k, k+1, ...` are RUP consequences of the slots before them. -/
def stepsM (t : MTree) : Nat → List (List (Nat × Nat)) → Bool
  | _, [] => true
  | k, hs :: rest =>
    (match t.get k with
     | some (P, N) => rupM t k N P hs
     | none => false) && stepsM t (k + 1) rest

/-- Masks of a literal list. -/
def toMask : List (Nat × Bool) → Nat × Nat
  | [] => (0, 0)
  | (v, b) :: ls =>
    if b then ((toMask ls).1 ||| 2 ^ v, (toMask ls).2) else ((toMask ls).1, (toMask ls).2 ||| 2 ^ v)

/-- Slots `i, i+1, ...` hold the masks of the given clauses. -/
def inputM (t : MTree) : Nat → List (List (Nat × Bool)) → Bool
  | _, [] => true
  | i, c :: cs => decide (t.get i = some (toMask c)) && inputM t (i + 1) cs

/-! ## Semantics and soundness -/

def MSat (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

def KH (a : Nat → Bool) (T F : Nat) : Prop :=
  ∀ v, (T.testBit v = true → a v = true) ∧ (F.testBit v = true → a v = false)

theorem bit_rest (P F v : Nat) :
    (P ^^^ (P &&& F)).testBit v = (P.testBit v && !F.testBit v) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases P.testBit v <;> cases F.testBit v <;> rfl

theorem ne_zero_of_bit {x v : Nat} (h : x.testBit v = true) : x ≠ 0 := by
  intro hx; rw [hx, Nat.zero_testBit] at h; exact Bool.false_ne_true h

theorem eq_of_bit_two_pow {u v : Nat} (h : (2 ^ u).testBit v = true) : u = v := by
  rw [Nat.testBit_two_pow] at h; exact of_decide_eq_true h

theorem kh_setT {a : Nat → Bool} {T F u : Nat} (h : KH a T F) (hu : a u = true) :
    KH a (T ||| 2 ^ u) F := by
  intro w
  refine ⟨fun hw => ?_, (h w).2⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · exact (h w).1 hw
  · rw [← eq_of_bit_two_pow hw]; exact hu

theorem kh_setF {a : Nat → Bool} {T F u : Nat} (h : KH a T F) (hu : a u = false) :
    KH a T (F ||| 2 ^ u) := by
  intro w
  refine ⟨(h w).1, fun hw => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · exact (h w).2 hw
  · rw [← eq_of_bit_two_pow hw]; exact hu

/-- The witness literal of a satisfied hint clause is not falsified: its bit survives. -/
theorem rest_bit {a : Nat → Bool} {P N T F : Nat} (hs : MSat a (P, N)) (h : KH a T F) :
    ∃ v, ((P ^^^ (P &&& F)).testBit v = true ∧ a v = true) ∨
      ((N ^^^ (N &&& T)).testBit v = true ∧ a v = false) := by
  obtain ⟨v, hv⟩ := hs
  refine ⟨v, ?_⟩
  rcases hv with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left
    refine ⟨?_, ha⟩
    rw [bit_rest]
    simp only at hp
    rw [hp]
    cases hF : F.testBit v
    · rfl
    · rw [(h v).2 hF] at ha; exact absurd ha (by decide)
  · right
    refine ⟨?_, ha⟩
    rw [bit_rest]
    simp only at hn
    rw [hn]
    cases hT : T.testBit v
    · rfl
    · rw [(h v).1 hT] at ha; exact absurd ha (by decide)

theorem hintStep_conflict {a : Nat → Bool} {P N T F u : Nat} (hs : MSat a (P, N))
    (h : KH a T F) (heq : hintStep P N T F u = .conflict) : False := by
  obtain ⟨v, hv⟩ := rest_bit hs h
  unfold hintStep at heq
  split at heq
  · next hP =>
    split at heq
    · next hN =>
      rcases hv with ⟨hb, _⟩ | ⟨hb, _⟩
      · exact ne_zero_of_bit hb hP
      · exact ne_zero_of_bit hb hN
    · split at heq <;> cases heq
  · split at heq <;> cases heq

theorem hintStep_next {a : Nat → Bool} {P N T F u T' F' : Nat} (hs : MSat a (P, N))
    (h : KH a T F) (heq : hintStep P N T F u = .next T' F') : KH a T' F' := by
  obtain ⟨v, hv⟩ := rest_bit hs h
  unfold hintStep at heq
  split at heq
  · next hP =>
    split at heq
    · cases heq
    · split at heq
      · next hN2 =>
        cases heq
        rcases hv with ⟨hb, _⟩ | ⟨hb, ha⟩
        · exact absurd hP (ne_zero_of_bit hb)
        · rw [hN2] at hb
          rw [← eq_of_bit_two_pow hb] at ha
          exact kh_setF h ha
      · cases heq
  · split at heq
    · next hc =>
      cases heq
      rcases hv with ⟨hb, ha⟩ | ⟨hb, _⟩
      · rw [hc.2] at hb
        rw [← eq_of_bit_two_pow hb] at ha
        exact kh_setT h ha
      · exact absurd hc.1 (ne_zero_of_bit hb)
    · cases heq

theorem rupM_sound {t : MTree} {bound : Nat} {a : Nat → Bool}
    (hdb : ∀ s, s < bound → ∀ c, t.get s = some c → MSat a c) :
    ∀ (hs : List (Nat × Nat)) (T F : Nat), KH a T F → rupM t bound T F hs = true → False := by
  intro hs
  induction hs with
  | nil => intro T F _ h; simp [rupM] at h
  | cons hu hs ih =>
    obtain ⟨h, u⟩ := hu
    intro T F hk hr
    simp only [rupM] at hr
    split at hr
    · next hlt =>
      split at hr
      · simp at hr
      · next P N hget =>
        have hsat := hdb h hlt (P, N) hget
        split at hr
        · next heq => exact hintStep_conflict hsat hk heq
        · next T' F' heq => exact ih T' F' (hintStep_next hsat hk heq) hr
        · simp at hr
    · simp at hr

theorem not_msat_kh {a : Nat → Bool} {P N : Nat} (h : ¬ MSat a (P, N)) : KH a N P := by
  intro v
  constructor
  · intro hn
    cases hav : a v
    · exact absurd ⟨v, Or.inr ⟨hn, hav⟩⟩ h
    · rfl
  · intro hp
    cases hav : a v
    · rfl
    · exact absurd ⟨v, Or.inl ⟨hp, hav⟩⟩ h

theorem stepsM_sound {t : MTree} {a : Nat → Bool} :
    ∀ (steps : List (List (Nat × Nat))) (k : Nat),
      (∀ s, s < k → ∀ c, t.get s = some c → MSat a c) → stepsM t k steps = true →
      ∀ s, s < k + steps.length → ∀ c, t.get s = some c → MSat a c := by
  intro steps
  induction steps with
  | nil => intro k hk _ s hs; exact hk s (by simpa using hs)
  | cons hs rest ih =>
    intro k hk hst
    simp only [stepsM, Bool.and_eq_true] at hst
    obtain ⟨h1, h2⟩ := hst
    have hk' : ∀ s, s < k + 1 → ∀ c, t.get s = some c → MSat a c := by
      intro s hs' c hc
      by_cases hsk : s < k
      · exact hk s hsk c hc
      · have hse : s = k := by omega
        subst hse
        split at h1
        · next P N hget =>
          rw [hget] at hc
          cases hc
          apply Classical.byContradiction
          intro hn
          exact rupM_sound hk hs N P (not_msat_kh hn) h1
        · simp at h1
    intro s hs' c hc
    exact ih (k + 1) hk' h2 s (by simp at hs'; omega) c hc

theorem msat_toMask {a : Nat → Bool} :
    ∀ (c : List (Nat × Bool)), (∃ l ∈ c, a l.1 = l.2) → MSat a (toMask c) := by
  intro c
  induction c with
  | nil => intro h; simp at h
  | cons l ls ih =>
    obtain ⟨v, b⟩ := l
    intro h
    simp only [List.mem_cons] at h
    obtain ⟨l', hl', hal⟩ := h
    have key : a v = b ∨ (∃ l ∈ ls, a l.1 = l.2) := by
      rcases hl' with rfl | hl'
      · exact Or.inl hal
      · exact Or.inr ⟨l', hl', hal⟩
    unfold toMask
    rcases key with hab | hrest
    · refine ⟨v, ?_⟩
      cases b
      · right; simp [Nat.testBit_or, hab]
      · left; simp [Nat.testBit_or, hab]
    · obtain ⟨w, hw⟩ := ih hrest
      refine ⟨w, ?_⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨Or.inl h1, h2⟩
      · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true]
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Or.inl h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩

theorem inputM_sound {t : MTree} {a : Nat → Bool} :
    ∀ (cls : List (List (Nat × Bool))) (i : Nat), inputM t i cls = true →
      (∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2) →
      ∀ s, i ≤ s → s < i + cls.length → ∀ c, t.get s = some c → MSat a c := by
  intro cls
  induction cls with
  | nil => intro i _ _ s h1 h2; simp at h2; omega
  | cons c cs ih =>
    intro i hin hsat s h1 h2 c' hc'
    simp only [inputM, Bool.and_eq_true, decide_eq_true_eq] at hin
    by_cases hs : s = i
    · subst hs
      rw [hin.1] at hc'
      cases hc'
      exact msat_toMask c (hsat c (List.mem_cons_self))
    · exact ih (i + 1) hin.2 (fun c hc => hsat c (List.mem_cons_of_mem _ hc)) s (by omega)
        (by simp at h2; omega) c' hc'

/-- The whole check: input slots, steps, and an empty clause among the checked slots. -/
def checkM (cls : List (List (Nat × Bool))) (t : MTree) (steps : List (List (Nat × Nat)))
    (e : Nat) : Bool :=
  inputM t 0 cls && stepsM t cls.length steps &&
    decide (e < cls.length + steps.length) && decide (t.get e = some (0, 0))

theorem unsat_of_parts {cls : List (List (Nat × Bool))} {t : MTree}
    {steps : List (List (Nat × Nat))} {e : Nat}
    (hin : inputM t 0 cls = true) (hst : stepsM t cls.length steps = true)
    (he : e < cls.length + steps.length) (hget : t.get e = some (0, 0)) :
    ¬ ∃ a : Nat → Bool, ∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2 := by
  rintro ⟨a, ha⟩
  have hdb := stepsM_sound steps cls.length
    (fun s hs c hc => inputM_sound cls 0 hin ha s (Nat.zero_le _) (by omega) c hc) hst
  obtain ⟨v, hv⟩ := hdb e he (0, 0) hget
  simp at hv

/-- `unsat_of_parts` with the input check and the number `m` of input
    clauses in one hypothesis, so that the steps and the bound on `e` state
    the start index as `m` (the commands' `name.inp`: one kernel evaluation
    of `cls` for both facts). -/
theorem unsat_of_input {cls : List (List (Nat × Bool))} {t : MTree}
    {steps : List (List (Nat × Nat))} {m e : Nat}
    (hin : (inputM t 0 cls && cls.length == m) = true) (hst : stepsM t m steps = true)
    (he : e < m + steps.length) (hget : t.get e = some (0, 0)) :
    ¬ ∃ a : Nat → Bool, ∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hin
  obtain ⟨h1, rfl⟩ := hin
  exact unsat_of_parts h1 hst he hget

theorem checkM_sound {cls : List (List (Nat × Bool))} {t : MTree}
    {steps : List (List (Nat × Nat))} {e : Nat} (h : checkM cls t steps e = true) :
    ¬ ∃ a : Nat → Bool, ∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2 := by
  simp only [checkM, Bool.and_eq_true, decide_eq_true_eq] at h
  exact unsat_of_parts h.1.1.1 h.1.1.2 h.1.2 h.2

theorem stepsM_append (t : MTree) :
    ∀ (l1 l2 : List (List (Nat × Nat))) (k : Nat),
      stepsM t k (l1 ++ l2) = (stepsM t k l1 && stepsM t (k + l1.length) l2) := by
  intro l1 l2
  induction l1 with
  | nil => intro k; simp [stepsM]
  | cons x xs ih =>
    intro k
    simp only [List.cons_append, stepsM, ih, Bool.and_assoc, List.length_cons]
    rw [show k + 1 + xs.length = k + (xs.length + 1) by omega]

theorem stepsM_append_of {t : MTree} {l1 l2 : List (List (Nat × Nat))} {k k' : Nat}
    (h1 : stepsM t k l1 = true) (h2 : stepsM t k' l2 = true) (hk : k + l1.length = k') :
    stepsM t k (l1 ++ l2) = true := by
  rw [stepsM_append, h1, hk, h2]; rfl

/-! ## Bridge to `Std.Sat.CNF` -/

open Std.Sat in
theorem cnf_unsat_of {cls : List (List (Nat × Bool))}
    (h : ¬ ∃ a : Nat → Bool, ∀ c ∈ cls, ∃ l ∈ c, a l.1 = l.2) :
    (CNF.mk (cls.map CNF.Clause.ofLiterals).toArray).Unsat := by
  intro a
  cases hev : CNF.eval a (CNF.mk (cls.map CNF.Clause.ofLiterals).toArray)
  · rfl
  · exfalso
    apply h
    refine ⟨a, fun c hc => ?_⟩
    have hmem : CNF.Clause.ofLiterals c ∈ CNF.mk (cls.map CNF.Clause.ofLiterals).toArray := by
      rw [CNF.Internal.mem_iff]
      simp only [List.mem_toArray, List.mem_map]
      exact ⟨c, hc, rfl⟩
    have hs := CNF.sat_of_mem ((CNF.sat_def a _).mpr hev) hmem
    obtain ⟨l, hl, hal⟩ := CNF.Clause.sat_iff_exists_mem_eq.mp hs
    rw [← CNF.Clause.mem_literals_iff, CNF.Clause.literals_ofLiterals] at hl
    exact ⟨l, hl, hal⟩

open Std.Sat

/-- The clauses of `f` as lists of literals, in order. The kernel evaluates
    this on the user's term in the input check (`inputM t 0 (litLists f)`). -/
def litLists (f : CNF Nat) : List (List (Nat × Bool)) :=
  f.clauses.toList.map CNF.Clause.literals

/-- Bridge to an arbitrary `CNF Nat`: if no assignment satisfies every
    literal list of `litLists f`, then `f` is unsatisfiable. -/
theorem unsat_of_literals {f : CNF Nat}
    (h : ¬ ∃ a : Nat → Bool, ∀ c ∈ litLists f, ∃ l ∈ c, a l.1 = l.2) : f.Unsat := by
  intro a
  cases hev : CNF.eval a f
  · rfl
  · exfalso
    apply h
    refine ⟨a, fun c hc => ?_⟩
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hc
    have hmem : cl ∈ f := by
      rw [CNF.Internal.mem_iff]
      exact Array.mem_toList_iff.mp hcl
    have hs := CNF.sat_of_mem ((CNF.sat_def a _).mpr hev) hmem
    obtain ⟨l, hl, hal⟩ := CNF.Clause.sat_iff_exists_mem_eq.mp hs
    exact ⟨l, CNF.Clause.mem_literals_iff.mpr hl, hal⟩

end LRATCatcher.Rup
