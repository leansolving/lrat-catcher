import LRATCatcher.Reflect

/-!
  `escLean`, the string escaping of the module generators, against Lean's
  own parser: for each sample `s`, the text `"` ++ `escLean s` ++ `"` parsed
  as a term (`Parser.runParserCategory`, whose input context normalizes
  CR LF to LF as the frontend does for a source file) is a string literal
  of value `s`. Samples: every ASCII character, a CR LF file with a tab
  (`crlf.cnf`), lone CRs, NUL, and non-ASCII characters. End to end: the
  command `lrat_dimacs_def` parsed from the escaped text of `crlf.cnf`
  defines `parseDimacs` of exactly the file content.

  Positive control: the escaping of earlier versions (only `\` and `"`)
  loses the CR of a CR LF.
-/

namespace LRATCatcher.Tests.EscapeTest

open Lean Elab Command

/-- The value of `"` ++ `esc s` ++ `"` read by Lean's term parser. -/
def readBack (env : Environment) (esc : String → String) (s : String) : Except String String := do
  let stx ← Parser.runParserCategory env `term ("\"" ++ esc s ++ "\"")
  match stx.isStrLit? with
  | some v => return v
  | none => throw s!"not a string literal: {stx}"

/-- Fails unless `s` reads back as itself through `escLean`. -/
def roundTrip (s : String) : CommandElabM Unit := do
  match readBack (← getEnv) escLean s with
  | .ok v => unless v == s do throwError "round trip changed {repr s} to {repr v}"
  | .error e => throwError "round trip of {repr s} failed: {e}"

/-- The escaping of earlier versions of the generators. -/
def oldEsc (s : String) : String := (s.replace "\\" "\\\\").replace "\"" "\\\""

run_cmd do
  let file ← IO.FS.readFile "LRATCatcher/Tests/crlf.cnf"
  unless (file.splitOn "\r\n").length > 2 && file.contains '\t' do
    throwError "fixture crlf.cnf has no CR LF or no tab"
  roundTrip file
  -- every ASCII character, alone and between letters
  for i in [0:128] do
    let c := Char.ofNat i
    roundTrip (String.singleton c)
    roundTrip ("a" ++ String.singleton c ++ "b")
  for s in ["a\r\nb", "\r\n\r\n", "a\rb", "\r", "\n\r", "x\x00y", "\\\n", "\\\r\n", "\"\r\n\"",
      "é ∀ 𝔽   \u0085 ﻿", "p cnf 1 1\r\n1 0\r\n", ""] do
    roundTrip s
  -- positive control: the old escaping drops the CR of a CR LF
  match readBack (← getEnv) oldEsc "a\r\nb" with
  | .ok v => unless v == "a\nb" do throwError "control: old escaping read back as {repr v}"
  | .error e => throwError "control: {e}"

-- end to end: the command as a generator writes it, parsed and elaborated
run_cmd do
  let file ← IO.FS.readFile "LRATCatcher/Tests/crlf.cnf"
  let src := "lrat_dimacs_def crlfBase \"" ++ escLean file ++ "\""
  let stx ← match Parser.runParserCategory (← getEnv) `command src with
    | .ok stx => pure stx
    | .error e => throwError "parse: {e}"
  elabCommand stx
  let some (.defnInfo v) := (← getEnv).find? ((← getCurrNamespace) ++ `crlfBase)
    | throwError "no crlfBase"
  unless v.value == mkApp (mkConst ``LRATCatcher.parseDimacs) (mkStrLit file) do
    throwError "crlfBase is not parseDimacs of the file content"

end LRATCatcher.Tests.EscapeTest
