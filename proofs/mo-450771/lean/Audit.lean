import Lean.Replay

/- Adapted from the local MSE-3202090 Audit.lean. This file is a
   verification tool and is never imported by the proof. -/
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

def sourceCounts (env : Environment) (used : Std.HashMap Name ConstantInfo) : IO Unit := do
  let mut upstream : NameSet := {}
  let mut un := 0
  for (n, _) in used do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName.toString.startsWith "OAI." then
      upstream := upstream.insert modName
      un := un + 1
  IO.println s!"OAI source modules represented in closure {upstream.toList.length} ({un} declarations)"

def main (_args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `TriangleMain}] {} 0
  let root := `OMA.solution
  let used ← collectNeeded env [root]
  sourceCounts env used
  for required in [
      `OAI.NumberTheory.Beal.Cyclic.global_of_spectral,
      `OAI.NumberTheory.Beal.Spectral.inequality,
      `OAI.NumberTheory.Beal.Cyclic.localBridge,
      `OAI.NumberTheory.Beal.Cyclic.Brocard.height_of_global,
      `OAI.NumberTheory.Beal.Cyclic.Brocard.pair_bound,
      `MO450771.bounded,
      `MO450771.finite,
      `TriangleKernel.complete] do
    unless used.contains required do
      throw (IO.userError s!"Missing dependency {required}")
    IO.println s!"Dependency present {required}"
  IO.println "Starting kernel replay from the empty environment at trust level 0"
  (← IO.getStdout).flush
  let out ← (← mkEmptyEnvironment 0).toKernelEnv.replay used
  let some (.thmInfo checked) := out.find? root
    | throw (IO.userError "Missing theorem after replay")
  let some (.thmInfo original) := env.find? root
    | throw (IO.userError "Missing source theorem")
  unless checked.type == original.type && checked.value == original.value do
    throw (IO.userError "Replay mismatch")
  IO.println s!"Fresh kernel accepted {root}"
