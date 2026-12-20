import LRATCatcher.RupCmd

/-!
  Tests for the RUP-only kernel checker (`lrat_reflect +rup`,
  `lrat_reflect_cnf +rup`). Each `#guard_msgs` on `#print axioms` asserts
  that the theorem depends on the standard axioms only (no native
  evaluation, no `sorryAx`). The negative controls (forged and mismatched
  inputs, RAT steps, chunk size 0) are in `Tests/Negative/N16.lean`, run by
  `scripts/soundness_tests.sh`.

  `php54.cnf`: PHP(5,4) in the clause order of `phpCnf 4` below;
  `php54.lrat`: its CaDiCaL 3.0.1 certificate (`--lrat --no-binary`,
  48 RUP additions, 7 deletion lines).
-/

namespace LRATCatcher.Tests

/-! ## File mode: the statement of `lrat_reflect +kernel` -/

-- 3 steps, default chunk size (one chunk)
lrat_reflect +rup tiny_rup "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

/-- info: 'LRATCatcher.Tests.tiny_rup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tiny_rup

-- the same statement as the kernel-mode command
lrat_reflect +kernel tiny_kernel_cmp "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"
example : (tiny_rup : _) = tiny_kernel_cmp := rfl
open Lean in
run_meta do
  let env ← getEnv
  let some a := env.find? ``tiny_rup | throwError "tiny_rup missing"
  let some b := env.find? ``tiny_kernel_cmp | throwError "tiny_kernel_cmp missing"
  unless a.type == b.type do throwError "statements differ"

-- 48 steps in chunks of 5 (10 chunks)
lrat_reflect +rup php54_file "LRATCatcher/Tests/php54.cnf" "LRATCatcher/Tests/php54.lrat" 5

/-- info: 'LRATCatcher.Tests.php54_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms php54_file

-- a PHP(4,3) cube leaf (unit clauses in the input)
lrat_reflect +rup php43_leaf1_rup "examples/php43/leaf1.cnf" "examples/php43/leaf1.lrat" 2

/-- info: 'LRATCatcher.Tests.php43_leaf1_rup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms php43_leaf1_rup

/-! ## Term mode: the statement is the user's term -/

def tinyDefR : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)], .ofLiterals [(0, false), (1, false)]] }

lrat_reflect_cnf +rup tiny_def_rup (tinyDefR) "LRATCatcher/Tests/tiny.cnf"
  "LRATCatcher/Tests/tiny.lrat"

example : tinyDefR.Unsat := tiny_def_rup

/-- info: 'LRATCatcher.Tests.tiny_def_rup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tiny_def_rup

/-- PHP(h+1, h): pigeon `i` in hole `j` is atom `i * h + j`; first the
    pigeon clauses, then for each hole the pairs of pigeons. -/
def phpCnf (h : Nat) : Std.Sat.CNF Nat :=
  let p := h + 1
  let pig := (List.range p).map fun i =>
    Std.Sat.CNF.Clause.ofLiterals ((List.range h).map fun j => (i * h + j, true))
  let hole := (List.range h).flatMap fun j => (List.range p).flatMap fun i =>
    ((List.range p).filter (i < ·)).map fun k =>
      Std.Sat.CNF.Clause.ofLiterals [(i * h + j, false), (k * h + j, false)]
  ⟨(pig ++ hole).toArray⟩

-- a generator applied to data, unchunked (one chunk of all 48 steps)
lrat_reflect_cnf +rup php54_gen (phpCnf 4) "LRATCatcher/Tests/php54.cnf"
  "LRATCatcher/Tests/php54.lrat" 1000

example : (phpCnf 4).Unsat := php54_gen

/-- info: 'LRATCatcher.Tests.php54_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms php54_gen

-- the same, chunked (chunks of 7: 7 chunks)
lrat_reflect_cnf +rup php54_gen7 (phpCnf 4) "LRATCatcher/Tests/php54.cnf"
  "LRATCatcher/Tests/php54.lrat" 7

/-- info: 'LRATCatcher.Tests.php54_gen7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms php54_gen7

-- the generated formula agrees with an inline copy of the text of
-- `php54.cnf` (a native cross-check; the kernel compares the term with the
-- clause table built from the file in `php54_gen.inp`, slot by slot the
-- literal sets of the clauses; literal order and repeated literals are not
-- compared)
#guard LRATCatcher.Rup.litLists (phpCnf 4) == LRATCatcher.Rup.litLists (LRATCatcher.parseDimacs "p cnf 20 45\n1 2 3 4 0\n5 6 7 8 0\n9 10 11 12 0\n13 14 15 16 0\n17 18 19 20 0\n-1 -5 0\n-1 -9 0\n-1 -13 0\n-1 -17 0\n-5 -9 0\n-5 -13 0\n-5 -17 0\n-9 -13 0\n-9 -17 0\n-13 -17 0\n-2 -6 0\n-2 -10 0\n-2 -14 0\n-2 -18 0\n-6 -10 0\n-6 -14 0\n-6 -18 0\n-10 -14 0\n-10 -18 0\n-14 -18 0\n-3 -7 0\n-3 -11 0\n-3 -15 0\n-3 -19 0\n-7 -11 0\n-7 -15 0\n-7 -19 0\n-11 -15 0\n-11 -19 0\n-15 -19 0\n-4 -8 0\n-4 -12 0\n-4 -16 0\n-4 -20 0\n-8 -12 0\n-8 -16 0\n-8 -20 0\n-12 -16 0\n-12 -20 0\n-16 -20 0\n")

/-! ## The auxiliary constants of a run -/

#check (php54_gen7.tree : LRATCatcher.Rup.MTree)
#check (php54_gen7.ok6 : LRATCatcher.Rup.stepsM php54_gen7.tree 87 php54_gen7.s6 = true)
#check (php54_gen7.inp : (LRATCatcher.Rup.inputM php54_gen7.tree 0
  (LRATCatcher.Rup.litLists (phpCnf 4)) &&
    (LRATCatcher.Rup.litLists (phpCnf 4)).length == 45) = true)

/-! ## Term mode, a term `CNF.mk (List.map ofLiterals L).toArray`: the kernel
    compares the table with `L` itself -/

lrat_reflect_cnf +rup tiny_list_rup
  (Std.Sat.CNF.mk (List.map Std.Sat.CNF.Clause.ofLiterals
    [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
     [(0, false), (1, false)]]).toArray)
  "LRATCatcher/Tests/tiny.cnf" "LRATCatcher/Tests/tiny.lrat"

/-- info: 'LRATCatcher.Tests.tiny_list_rup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tiny_list_rup

#check (tiny_list_rup.inp : (LRATCatcher.Rup.inputM tiny_list_rup.tree 0
  [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
   [(0, false), (1, false)]] &&
    [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
     [(0, false), (1, false)]].length == 4) = true)

/-! `name.refute` is the public plain-form result (README, `+rup` section):
    in the list form its statement is about `L` itself. -/
example : ¬ ∃ a : Nat → Bool,
    ∀ c ∈ [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
      [(0, false), (1, false)]], ∃ l ∈ c, a l.1 = l.2 := tiny_list_rup.refute

/-- info: 'LRATCatcher.Tests.tiny_list_rup.refute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tiny_list_rup.refute

end LRATCatcher.Tests
