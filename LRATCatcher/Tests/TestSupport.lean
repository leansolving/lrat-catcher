import Lean

/-!
  Helpers shared by the test modules that check that a command fails and
  adds nothing (`StatementFidelityTest`, `CommandValidateTest`).
-/

namespace LRATCatcher.Tests

open Lean Elab Command

/-- Fails if the constant `n` of the current namespace exists. -/
def absent (n : Name) : CommandElabM Unit := do
  let full := (← getCurrNamespace) ++ n
  if (← getEnv).contains full then throwError "{full} is in the environment"

/-- `#rejects n "s" in cmd`: `cmd` fails with an error that contains `s`, and
    the constant `n` of the current namespace is absent afterwards. The
    messages of `cmd` are dropped. -/
elab "#rejects " n:ident ppSpace s:str " in " c:command : command => do
  let saved := (← get).messages
  modify fun st => { st with messages := {} }
  let mut texts : List String := []
  try elabCommand c catch e => texts := [← e.toMessageData.toString]
  for m in (← get).messages.toList do
    if m.severity == .error then texts := (← m.data.toString) :: texts
  modify fun st => { st with messages := saved }
  unless texts.any (fun t => (t.splitOn s.getString).length > 1) do
    throwError "#rejects: no error contains '{s.getString}'; errors: {texts}"
  absent n.getId

end LRATCatcher.Tests
