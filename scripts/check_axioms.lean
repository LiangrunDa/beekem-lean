import Lean
import Proofs

open Lean

/- Walk the actual modules, including private declarations and those outside namespace Proofs. -/
run_cmd do
  let env ← getEnv
  let mut paths := (← System.FilePath.walkDir "Proofs").filter (·.extension == some "lean")
  paths := paths.push "Proofs.lean"
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for path in paths.qsort (fun a b => a.toString < b.toString) do
    let mod := (String.intercalate "." (path.withExtension "").components).toName
    let some idx := env.getModuleIdx? mod
      | throwError "{path} is missing from the imports of Proofs.lean"
    for c in env.header.moduleData[idx.toNat]!.constants do
      let axioms ← collectAxioms c.name
      let unexpected := axioms.filter fun ax =>
        ! [`propext, `Classical.choice, `Quot.sound].contains ax
      if !unexpected.isEmpty then
        throwError "{path} — {c.name} depends on forbidden axioms {unexpected}"
      if c.isTheorem then
        theorems := theorems + 1
        logInfo m!"{c.name} ✓  {axioms}"
      checked := checked + 1
  if theorems == 0 then throwError "No theorems were checked"
  logInfo m!"Checked {paths.size} modules, {checked} declarations and {theorems} theorems (including generated helpers)."
