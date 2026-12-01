import LRATCatcher.Basic

/-!
  Test support for `StatementFidelityTest` (section `InitRec`): a definition
  whose compiled value is the result of an initializer (`@[init]`), which
  runs when a module imports this one. Native evaluation of `initCtl` gives
  the formula of `wrongInit` (two clauses), not the definition (one clause).
-/

namespace LRATCatcher.Tests.InitSupport

def wrongInit : IO (Std.Sat.CNF Nat) := pure (LRATCatcher.parseDimacs "p cnf 1 2\n1 0\n-1 0\n")

@[init wrongInit] def initCtl : Std.Sat.CNF Nat := LRATCatcher.parseDimacs "p cnf 1 1\n1 0\n"

end LRATCatcher.Tests.InitSupport
