import Lean.Replay
import Lean.Compiler.Old

/-!
# Kernel replay of the one-spare counting theorem

After building the project, run `lake env lean -j1 --run Replay.lean`.
This script reads the project modules reachable from `SpareOne`. The base
environment imports only external modules. Replay checks project declarations
in the installed Lean kernel, then a traversal of their logical dependencies
checks the axiom policy, including for repeated proof bodies. The optional
argument `SpareOne.Counting` limits the run to the single-batch development.
-/

open Lean

private def projectModule (m : Name) : Bool :=
  [`SpareOne, `Endpoint, `ColoringFiveQuarters, `ColoringTriangleFree].any (·.isPrefixOf m)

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

private def collectProject (root : Name) : IO ReplayInput := do
  let mut modules : NameSet := {}
  let mut dependencies : NameSet := {}
  let mut owners : NameMap Name := {}
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut duplicates := 0
  let mut todo := [root]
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

/-- Follow every declaration body, including the code of the excluded runtime helpers.
The existing external libraries are trusted, but their axioms are checked too. -/
private def auditAxioms (input : ReplayInput) (kernel : Kernel.Environment) : IO Unit := do
  let mut todo := input.declarations.toList.map Prod.fst
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some c := (kernel.find? n).orElse (fun _ => input.declarations[n]?) |
      throw <| IO.userError s!"Unresolved dependency {n}"
    if c matches .axiomInfo _ then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      axioms := axioms.insert n
    for d in c.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  IO.println s!"Traversed {seen.size} declarations including transitive dependencies."
  IO.println s!"Axioms used {axioms.toArray.qsort Name.lt}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root ← match args with
    | [] => pure `SpareOne
    | ["SpareOne.Counting"] => pure `SpareOne.Counting
    | _ => throw <| IO.userError "Usage: lean --run Replay.lean [SpareOne.Counting]"
  IO.println s!"Replay root {root}."
  let input ← collectProject root
  let coreTargets := [`SpareOne.reachable_on_colorings, `SpareOne.forest_coercivity,
    `SpareOne.kernel_eq_vertexColor, `SpareOne.sampler_gap, `SpareOne.sampler_mixing,
    `SpareOne.EdgeOrder.exists_order, `SpareOne.EdgeOrder.exact_count,
    `SpareOne.EdgeOrder.law, `SpareOne.EdgeOrder.count_success]
  let targets := if root == `SpareOne then
    coreTargets ++ [`SpareOne.list_count, `SpareOne.delta_plus_one,
      `SpareOne.list_count_confidence, `SpareOne.delta_plus_one_confidence,
      `SpareOne.amplified_cost, `SpareOne.tapeEstimate_success,
      `SpareOne.tapeMedian_fair, `SpareOne.delta_plus_one_fpras]
    else coreTargets
  for target in targets do
    unless input.declarations[target]? matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing target theorem {target}"
  let imports := input.dependencies.toArray.map fun m => ({module := m} : Import)
  let base ← importModules imports {} (trustLevel := 0)
  for m in base.header.modules do
    if projectModule m.module then
      throw <| IO.userError s!"Unexpected project import {m.module} in the base environment"
  let mut proofs := 0
  let mut helpers := 0
  let mut newDecls := 0
  let mut newProofs := 0
  let mut newHelpers := 0
  for (n, c) in input.declarations do
    if (base.toKernelEnv.find? n).isSome then
      throw <| IO.userError s!"Project declaration {n} is already in the base environment"
    if c.isUnsafe || (c.isPartial && !runtimeHelper input c) || (c matches .axiomInfo _) then
      throw <| IO.userError s!"Unexpected declaration kind for {n}"
    if (`SpareOne).isPrefixOf (input.owners.find? n).get! then
      newDecls := newDecls + 1
      if c.isTheorem then newProofs := newProofs + 1
      if c.isPartial then newHelpers := newHelpers + 1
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
  let newModules := input.modules.toArray.filter fun m => (`SpareOne).isPrefixOf m
  IO.println s!"Among these, {newModules.size} SpareOne modules contributed {newDecls - newHelpers} checked declarations including {newProofs} theorems."
  for target in targets do IO.println s!"Replayed {target}"
  auditAxioms input kernel
