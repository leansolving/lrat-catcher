/-!
  # LRATCatcher.GenRoot — the `--root` option of the module generators

  `lratcatch-cover-parallel`, `lratcatch-stream-gen` and `lratcatch-cover-stream`
  write their module set under a module-name root `R` (default
  `LRATCatcher.Generated`), into the directory `R` with `.` → `/`, relative to
  the current directory. `genRootError?` is the check all three run before
  they read their input files or write or delete anything; it looks only at
  the root and at the current directory.
-/

namespace LRATCatcher

/-- A component of a module root: nonempty, a letter or `_` first, then
    letters, digits or `_` (ASCII). -/
def validRootComponent (c : String) : Bool :=
  match c.toList with
  | [] => false
  | h :: t => (h.isAlpha || h == '_') && t.all (fun x => x.isAlpha || x.isDigit || x == '_')

/-- The error message for a module root `root` given to a generator, or
    `none` if it is accepted.

    Refused: a root that is not a dotted Lean module name (`validRootComponent`
    for each component; this excludes `.A`, which would make the directory
    absolute, `A.`, `A..B` and `1A.B`).

    A root whose first component is `LRATCatcher` is accepted only if the
    current directory is not the root of a Lake package (it has neither
    `lakefile.toml` nor `lakefile.lean`), or if it contains this file,
    `LRATCatcher/GenRoot.lean`: then it is the lrat-catcher checkout, and
    modules written under `LRATCatcher/` are in the package in which Lake
    resolves them. In any other package directory Lake resolves every module
    `LRATCatcher.…` in the lrat-catcher dependency, so a build would use other
    files than the ones written. The lakefile is not parsed. -/
def genRootError? (root : String) : IO (Option String) := do
  let comps := root.splitOn "."
  unless comps.all validRootComponent do
    return some (s!"--root '{root}' is not a dotted Lean module name (components " ++
      "separated by single dots, each a letter or '_' followed by letters, digits or '_')")
  if comps.headD "" == "LRATCatcher" then
    let isPackage := (← System.FilePath.pathExists "lakefile.toml") ||
      (← System.FilePath.pathExists "lakefile.lean")
    let isCheckout ← System.FilePath.pathExists "LRATCatcher/GenRoot.lean"
    if isPackage && !isCheckout then
      return some (s!"--root '{root}': modules named LRATCatcher.* are resolved in the " ++
        "lrat-catcher package, not in the package of the current directory; " ++
        "a project that depends on lrat-catcher must pass --root <its own package>.Generated")
  return none

end LRATCatcher
