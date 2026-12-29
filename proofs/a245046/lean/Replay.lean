import Lean.Replay

/-!
Fresh kernel check for a selected set of theorems.
Run with: lean -j1 -s65536 --run Replay.lean External A245046.external_reduction

This is a separate verification tool. No proof module imports this file.
The original environment is used solely as a source of declarations.
The checks use Lean.Kernel.Environment.replay in an empty environment.
-/

open Lean

def collectNeeded (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut used : Std.HashMap Name ConstantInfo := {}
  let mut theoremCount := 0
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if used.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"Unknown declaration {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"Unexpected non-kernel declaration {n}")
    if ci.isAxiom then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
      axioms := axioms.insert n
    if ci.isTheorem then theoremCount := theoremCount + 1
    used := used.insert n ci
    if let .inductInfo info := ci then
      for dep in info.all do
        if !used.contains dep then todo := dep :: todo
    if let .quotInfo _ := ci then
      if !used.contains `Eq then todo := `Eq :: todo
    for dep in ci.getUsedConstantsAsSet do
      if !used.contains dep then todo := dep :: todo
  IO.println s!"Dependency closure contains {used.size} declarations and {theoremCount} theorems"
  IO.println s!"Axioms {axioms.toList}"
  return used


/-- Attribute declarations by their actual source module in the input
environment, rather than by their namespace or list of imported modules. -/
def sourceCounts (env : Environment) (used : Std.HashMap Name ConstantInfo) : IO Unit := do
  let mut upstream : NameSet := {}
  let mut tens : NameSet := {}
  let mut un := 0
  let mut tn := 0
  for (n, _) in used do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    let path := modName.toString
    if path.startsWith "OAI." then
      upstream := upstream.insert modName
      un := un + 1
    if path.startsWith "OAI.NumberTheory.Transcendence.Tensor." then
      tens := tens.insert modName
      tn := tn + 1
  IO.println s!"OAI source modules represented in this closure {upstream.toList.length} ({un} declarations)"
  IO.println s!"Of these, Transcendence.Tensor modules {tens.toList.length} ({tn} declarations)"

def requireLink (used : Std.HashMap Name ConstantInfo) : IO Unit := do
  for required in [`OAI.NumberTheory.Vojta.truncated_height_inequality,
      `OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup] do
    unless used.contains required do
      throw (IO.userError s!"Proof is missing the expected height theorem {required}")
    IO.println s!"OAI theorem present {required}"

def main (args : List String) : IO Unit := do
  let moduleName :: targets := args | throw (IO.userError "Supply the module and theorems")
  if targets.isEmpty then throw (IO.userError "Supply at least one theorem")
  let names := targets.map String.toName
  initSearchPath (← findSysroot)
  let modName := moduleName.toName
  let env ← importModules #[{module := modName}] {} 0
  IO.println "Combined dependency closure for the selected targets"
  let used ← collectNeeded env names
  if names.contains `OMA.solution || names.contains `A245046.external_reduction then
    requireLink used
  for (name, _) in used do
    if name.toString.startsWith "OMA.S_" || name.toString.startsWith "OMA.R_" then
      throw (IO.userError s!"Unexpected statement or reduction dependency {name}")
  sourceCounts env used
  IO.println "Starting kernel replay from the empty environment at trust level 0"
  (← IO.getStdout).flush
  let out ← (← mkEmptyEnvironment 0).toKernelEnv.replay used
  for n in names do
    let some (.thmInfo checked) := out.find? n
      | throw (IO.userError s!"Missing theorem after replay {n}")
    let some (.thmInfo original) := env.find? n
      | throw (IO.userError s!"Missing source theorem {n}")
    unless checked.type == original.type && checked.value == original.value do
      throw (IO.userError s!"Replay mismatch {n}")
    IO.println s!"Fresh kernel accepted {n}"




