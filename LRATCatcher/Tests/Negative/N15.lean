import LRATCatcher.Reflect
import LRATCatcher.Tests.TestSupport

/-! N15: a constant `n._unsafe_rec`, which the code generator compiles in
    place of `n` (`Lean.Compiler.LCNF.getDeclInfo?`), declared next to `n`.
    Positive control: `recCtl` evaluates to two clauses, its definition to
    one, so the replacement takes effect. `lrat_assert_unsat` rejects a base
    with such a constant (control: accepted for the same theorem about a base
    without one).

    These cases were part of `Tests/StatementFidelityTest.lean` (which keeps
    the cases of `lrat_dimacs_def` with a pre-declared and a handler-added
    `_unsafe_rec` constant: they compile). C output (`lean -c`, which
    `lake build` runs) of a module that declares both `n._unsafe_rec` and `n`
    panics in `Lean.Compiler.LCNF.getImpureDeclIndices` on Lean v4.36.0,
    once per later declaration, which makes the build of a large module loop.
    `lake env lean` and `lake lean` emit no C. Logs `N15_CHECKED` when all
    checks ran. Expected: exit 0, the marker is printed.

    Run by scripts/soundness_tests.sh (not part of the default build target). -/

namespace LRATCatcher.Tests.N15

open Lean Elab Command

#guard (LRATCatcher.parseDimacs "p cnf 1 1\n1 0\n").clauses.size == 1

-- positive control: a pre-declared `_unsafe_rec` constant replaces the definition
def recCtl._unsafe_rec : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "p cnf 1 2\n1 0\n-1 0\n"
def recCtl : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "p cnf 1 1\n1 0\n"
example : recCtl = LRATCatcher.parseDimacs "p cnf 1 1\n1 0\n" := rfl
#guard recCtl.clauses.size == 2

-- `lrat_assert_unsat` rejects a base with an `_unsafe_rec` constant
/-- The CNF of `tiny.cnf` as a literal term. -/
def tinyDef : Std.Sat.CNF Nat :=
  { clauses := #[.ofLiterals [(0, true), (1, true)], .ofLiterals [(0, false), (1, true)],
                 .ofLiterals [(0, true), (1, false)], .ofLiterals [(0, false), (1, false)]] }
lrat_reflect_cnf clean_reflect_cnf (tinyDef) "LRATCatcher/Tests/tiny.lrat"
def cleanFinBase : Std.Sat.CNF Nat := tinyDef
theorem cleanFinal : cleanFinBase.Unsat := clean_reflect_cnf
-- control: accepted for a base without the constant
lrat_assert_unsat cleanFinal cleanFinBase
def recFinBase._unsafe_rec : Std.Sat.CNF Nat := tinyDef
def recFinBase : Std.Sat.CNF Nat := tinyDef
theorem recFinal : recFinBase.Unsat := clean_reflect_cnf
#rejects assertRec "carries [the constant LRATCatcher.Tests.N15.recFinBase._unsafe_rec (compiled in its place)]" in
  lrat_assert_unsat recFinal recFinBase

run_cmd logInfo "N15_CHECKED"

end LRATCatcher.Tests.N15

#eval IO.println "NEGTEST_MARKER_END"
