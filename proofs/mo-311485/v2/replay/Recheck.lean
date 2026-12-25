import Lean

/-!
Reconstruct the selected ordinary Lean declarations in a clean process.
All names/expressions come from the adjacent, pinned export reader. No type
checking is outsourced to that reader. Each new declaration goes through
Lean's kernel with checking enabled. No new axioms are accepted.
-/
open Lean

namespace Replay311485

@[inline] def word (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256 * (b[i+1]!.toNat + 256 * (b[i+2]!.toNat + 256 * b[i+3]!.toNat))

def strAt (b : ByteArray) (i : Nat) : IO (String × Nat) := do
  let j := i+4+word b i
  unless j ≤ b.size do throw <| IO.userError "short string"
  let some s := String.fromUTF8? (b.extract (i+4) j) | throw <| IO.userError "bad utf8"
  return (s,j)

def parseNames (b : ByteArray) : IO (Array Name × Nat) := do
  let count := word b 0
  let mut ns : Array Name := (Array.emptyWithCapacity count).push .anonymous
  let mut i := 16
  while ns.size < count do
    let pre := ns[word b (i+1)]!
    match b[i]!.toNat with
    | 1 =>
      let (s,j) ← strAt b (i+5)
      ns := ns.push (.str pre s)
      i := j
    | 2 =>
      ns := ns.push (.num pre (word b (i+5)))
      i := i + 9
    | _ => throw <| IO.userError "bad name tag"
  unless i == 16+word b 12 do throw <| IO.userError "name table length"
  return (ns,i)

def parseLevels (b : ByteArray) (i0 : Nat) (ns : Array Name) :
    IO (Array Level × Nat) := do
  let mut ls : Array Level := #[.zero]
  let stop := i0+4+word b i0
  let mut i := i0+4
  while i < stop do
    let k := word b (i+1)
    match b[i]!.toNat with
    | 1 => ls := ls.push (.param ns[k]!); i := i+5
    | 2 => ls := ls.push (.succ ls[k]!); i := i+5
    | 3 => ls := ls.push (.max ls[k]! ls[word b (i+5)]!); i := i+9
    | 4 => ls := ls.push (.imax ls[k]! ls[word b (i+5)]!); i := i+9
    | _ => throw <| IO.userError "bad level tag"
  unless i == stop do throw <| IO.userError "level table length"
  return (ls, i)

def getList {α : Type} [Inhabited α] (a : Array α) (b : ByteArray) (i : Nat) :
    List α × Nat := Id.run do
  let sz := word b i
  let mut res := []
  for j in [:sz] do
    res := a[word b (i+4*(sz-j))]! :: res
  return (res,i+4*(sz+1))

def getBinder (t : UInt8) : BinderInfo :=
  match t.toNat with
  | 0 => .default
  | 1 => .implicit
  | 2 => .strictImplicit
  | _ => .instImplicit

def parseDecl (b : ByteArray) (i : Nat) (ns : Array Name) (es : Array Expr) :
    IO (Declaration × Nat × Name) := do
  let n := ns[word b (i+1)]!
  let (lv, j) := getList ns b (i+5)
  let ty := es[word b j]!
  let v := word b (j+4)
  let mut k := j+8
  match b[i]!.toNat with
  | 11 => return (.thmDecl {name := n, levelParams := lv, type := ty, value := es[v]!}, k, n)
  | 12 =>
    let h ← match b[k]!.toNat with
      | 0 => pure ReducibilityHints.opaque
      | 1 => pure ReducibilityHints.abbrev
      | 2 => pure (ReducibilityHints.regular (word b (k+1)).toUInt32)
      | _ => throw <| IO.userError "bad reduction hint"
    k := k + (if b[k]! == 2 then 5 else 1)
    return (.defnDecl {name := n, levelParams := lv, type := ty, value := es[v]!, hints := h, safety := .safe}, k, n)
  | 13 => return (.opaqueDecl {name := n, levelParams := lv, type := ty, value := es[v]!, isUnsafe := false}, k, n)
  | 14 =>
    let count := word b k
    k := k+4
    let mut cs : Array Constructor := #[]
    for _ in [:count] do
      cs := cs.push { name := ns[word b k]!, type := es[word b (k+4)]! }
      k := k + 8
    return (.inductDecl lv v [{name := n, type := ty, ctors := cs.toList}] false, k, n)
  | _ => throw <| IO.userError "bad declaration tag"

def replay (env0 : Environment) (b : ByteArray) : IO Environment := do
  let (ns, stop) ← parseNames b
  let (ls, start) ← parseLevels b stop ns
  let mut es : Array Expr := Array.emptyWithCapacity (word b 4)
  let mut i := start
  let mut env := env0.toKernelEnv
  let mut cnt := 0
  while i < b.size do
    let a := word b (i+1)
    match b[i]!.toNat with
    | 1 => es := es.push (.bvar a); i := i + 5
    | 2 => es := es.push (.sort ls[a]!); i := i + 5
    | 3 =>
      let (us,j) := getList ls b (i+5)
      es := es.push (.const ns[a]! us)
      i := j
    | 4 =>
      let f := es[a]!
      let x := es[word b (i+5)]!
      es := es.push (.app f x)
      i := i + 9
    | 5 | 6 =>
      let ty := es[a]!
      let body := es[word b (i+5)]!
      let n := ns[word b (i+9)]!
      let bi := getBinder b[i+13]!
      let e := if b[i]! == 5 then Expr.lam n ty body bi else Expr.forallE n ty body bi
      es := es.push e
      i := i + 14
    | 7 =>
      let ty := es[a]!
      let v := es[word b (i+5)]!
      let body := es[word b (i+9)]!
      es := es.push (.letE ns[word b (i+13)]! ty v body (b[i+17]! != 0))
      i := i + 18
    | 8 =>
      let structureExpr := es[a]!
      es := es.push (.proj ns[word b (i+5)]! (word b (i+9)) structureExpr)
      i := i + 13
    | 9 =>
      let (s,j) ← strAt b (i+1)
      let some n := s.toNat? | throw <| IO.userError "bad nat"
      es := es.push (.lit (.natVal n))
      i := j
    | 10 =>
      let (s,j) ← strAt b (i+1)
      es := es.push (.lit (.strVal s))
      i := j
    | _ =>
      let (d,j,n) ← parseDecl b i ns es
      match env.addDeclCore 0 0 d none with
      | .ok next => env := next
      | .error err =>
        let msg ← (err.toMessageData {}).toString
        throw <| IO.userError s!"kernel rejected #{cnt+1} {n}: {msg}"
      i := j
      cnt := cnt+1
  unless i == b.size && cnt == word b 8 && es.size == word b 4 do
    throw <| IO.userError "count mismatch"
  IO.println s!"{env0.mainModule}: {cnt} declarations checked, {es.size} expression nodes"
  return Environment.ofKernelEnv env

end Replay311485

def main (args : List String) : IO Unit := do
  let [cfg, base, mod, input, output] := args
    | throw <| IO.userError "usage: Replay setup.json imports.txt Mod input.bin output.olean"
  initSearchPath (← findSysroot)
  let setup ← ModuleSetup.load cfg
  let names := (← IO.FS.readFile base).splitOn "\n" |>.map String.trimAscii |>.map (·.toString)
  let imports := ((names.filter (· != "")).map (fun n => ({module := n.toName} : Import))).toArray
  let initial ← importModules imports {} (trustLevel := 0) (arts := setup.importArts)
  let result ← Replay311485.replay (initial.setMainModule mod.toName) (← IO.FS.readBinFile input)
  writeModule result output

