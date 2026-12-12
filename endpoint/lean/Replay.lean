import Lean.Replay
import Lean.Compiler.Old

/-!
# Replay the Endpoint project in the kernel

Run `env LEAN_NUM_THREADS=1 lake env lean -j1 --run Replay.lean` after building
`Endpoint`. The script reads project declarations from the compiled files
reachable from that root. It loads only their non-project dependencies into
a new environment and sends the project declarations to Lean's kernel again.

This supplements `Audit.lean`, which checks the permitted logical dependencies.
The replay trusts the installed Lean kernel and non-project imports. Generated
partial code for recursion is excluded, with the same checks as in the audit.
-/

open Lean

private def projectModule (m : Name) : Bool :=
  [`Endpoint, `ColoringFiveQuarters, `ColoringTriangleFree].any (·.isPrefixOf m)

/-- The last module-data part contains private declarations as well. -/
private def loadProjectModule (m : Name) : IO ModuleData := do
  let path ← findOLean m
  let mut files := #[path]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName path
    if !(← part.pathExists) then break
    files := files.push part
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw <| IO.userError s!"Cannot read {path}"
  return data

structure ReplayInput where
  modules : NameSet := {}
  dependencies : NameSet := {}
  owners : NameMap Name := {}
  declarations : Std.HashMap Name ConstantInfo := {}
  duplicates : Nat := 0

private def collectProject : IO ReplayInput := do
  let mut modules : NameSet := {}
  let mut dependencies : NameSet := {}
  let mut owners : NameMap Name := {}
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut duplicates := 0
  let mut todo := [`Endpoint]
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail!
    if modules.contains m then continue
    modules := modules.insert m
    let data ← loadProjectModule m
    for imp in data.imports do
      if projectModule imp.module then
        todo := imp.module :: todo
      else
        dependencies := dependencies.insert imp.module
    for c in data.constants do
      if let some d := declarations[c.name]? then
        match c, d with
        | .thmInfo a, .thmInfo b =>
          unless a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
            throw <| IO.userError s!"Incompatible project theorems named {c.name} in {m}"
          -- Different modules can generate the same theorem with different proof bodies.
          -- Check each extra body under a fresh name, retaining the original type and value.
          let n := Name.num `ReplayCopy duplicates
          if declarations.contains n then throw <| IO.userError s!"Name collision at {n}"
          declarations := declarations.insert n (.thmInfo { a with name := n, all := [n] })
          owners := owners.insert n m
        | _, _ => throw <| IO.userError s!"Duplicate project definition {c.name} in {m}"
        duplicates := duplicates + 1
        continue
      owners := owners.insert c.name m
      declarations := declarations.insert c.name c
  return {modules, dependencies, owners, declarations, duplicates}

private def runtimeHelper (input : ReplayInput) (c : ConstantInfo) : Bool :=
  match Compiler.isUnsafeRecName? c.name with
  | some n =>
    match input.declarations[n]?, c with
    | some (.defnInfo d), .defnInfo _ =>
      c.isPartial && d.safety == .safe && input.owners.find? c.name == input.owners.find? n
    | _, _ => false
  | none => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let input ← collectProject
  let imports := input.dependencies.toArray.map fun m => ({module := m} : Import)
  let base ← importModules imports {} (trustLevel := 0)
  for m in base.header.modules do
    if projectModule m.module then
      throw <| IO.userError s!"Unexpected project import {m.module} in the base environment"
  let mut proofs := 0
  let mut helpers := 0
  for (n, c) in input.declarations do
    if (base.toKernelEnv.find? n).isSome then
      throw <| IO.userError s!"Project declaration {n} is already in the base environment"
    if c.isUnsafe || (c.isPartial && !runtimeHelper input c) || (c matches .axiomInfo _) then
      throw <| IO.userError s!"Unexpected declaration kind for {n}"
    if c.isPartial then helpers := helpers + 1
    if c.isTheorem then proofs := proofs + 1
  if proofs == 0 then throw <| IO.userError "The project has no theorems to replay"
  IO.println s!"Collected {input.declarations.size} declarations in {input.modules.size} project modules."
  IO.println s!"Checking {input.duplicates} repeated theorem proofs under fresh names."
  IO.println s!"The base environment contains {base.header.modules.size} non-project modules."
  let checked ← base.replay input.declarations
  -- Replay populates the kernel map directly, bypassing elaborator lookups.
  let kernel := checked.toKernelEnv
  for (n, c) in input.declarations do
    if !c.isPartial && (kernel.find? n).isNone then
      throw <| IO.userError s!"Missing declaration after replay {n}"
  IO.println s!"Kernel replay checked {input.declarations.size - helpers} declarations including {proofs} theorems."
  IO.println s!"Excluded {helpers} generated runtime helpers with checked definitions."
