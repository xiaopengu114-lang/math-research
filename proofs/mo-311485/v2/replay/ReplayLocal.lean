import Lean
import Lean.Replay

/-!
# Replay the compiled application separately

This optional second pass starts from the two proof inputs and the project's
Mathlib imports. It never imports the application's own modules. Instead, it
reads the declarations in their object files and uses Lean's standard replay
function. Only the ordinary (non-module) files produced by verify.py are used.
-/
open Lean

def localNames : List String :=
  ["MO311485", "Quadratic", "Poles", "Twist", "Regular", "Bilateral", "Consequences",
   "Classes", "Converse", "Discriminant", "Orientations", "Relative", "DegreeTowers",
   "Radicals", "Signs", "SignedArray", "Results"]

def main (args : List String) : IO Unit := do
  let [arg] := args | throw <| IO.userError "usage: lean --run ReplayLocal.lean BUILD"
  let build ← IO.FS.realPath arg
  initSearchPath (← findSysroot)
  searchPathRef.modify fun sp => build :: sp
  let setup ← ModuleSetup.load (build / "Results.json")
  let mut imports : Array Import := #[{module := `ProofInputs}]
  let mut newDecls : Std.HashMap Name ConstantInfo := {}
  for mod in localNames do
    let (data, _) ← readModuleData (build / (mod ++ ".olean"))
    for imp in data.imports do
      if (`Mathlib).isPrefixOf imp.module && !imports.any (·.module == imp.module) then
        imports := imports.push {module := imp.module}
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        match ci.name with
        | .str _ "_unsafe_rec" =>
          IO.println s!"Compiler-only auxiliary, excluded by Lean.Replay: {ci.name}"
          continue
        | _ => throw <| IO.userError s!"unexpected nonlogical constant {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"unexpected application axiom {ci.name}"
      if newDecls.contains ci.name then
        throw <| IO.userError s!"duplicate declaration {ci.name}"
      newDecls := newDecls.insert ci.name ci
      count := count + 1
    unless count > 0 do throw <| IO.userError s!"empty module {mod}"
    IO.println s!"{mod}: {count} constants"
  let env ← importModules imports {} (trustLevel := 0) (arts := setup.importArts)
  for (n, _) in newDecls do
    if env.contains n then
      throw <| IO.userError s!"declaration already present in base: {n}"
  let checked ← env.toKernelEnv.replay newDecls
  for (n, _) in newDecls do
    unless (checked.find? n).isSome do
      throw <| IO.userError s!"missing declaration after replay: {n}"
  IO.println s!"PASS Lean.Replay: {newDecls.size} application constants across {localNames.length} modules."
