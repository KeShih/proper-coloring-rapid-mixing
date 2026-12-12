import Endpoint
import Lean.Compiler.Old
import Lean.Util.CollectAxioms

/-! Check every kernel declaration from the imported project modules.
Select by module of origin to cover private names and generated declarations.
This audit checks logical dependencies. The theorem statements in Check.lean
specify which hypotheses are still required. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  let mut helpers : Nat := 0
  let mut privateDecls : Nat := 0
  let mut failures : Nat := 0
  let mut used : NameSet := {}
  let mut deps : NameSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    unless [`Endpoint, `ColoringFiveQuarters, `ColoringTriangleFree].any
        (fun root => root.isPrefixOf mod.module) do continue
    modules := modules + 1
    for c in data.constants do
      decls := decls + 1
      if c.isTheorem then proofs := proofs + 1
      if isPrivateName c.name then privateDecls := privateDecls + 1
      -- Lean also generates an executable implementation of a checked
      -- recursive definition. Its dependencies are still audited below.
      let helper := match Compiler.isUnsafeRecName? c.name with
        | some n => match env.find? n, c with
          | some (.defnInfo d), .defnInfo _ =>
            c.isPartial && d.safety == .safe &&
              env.getModuleIdxFor? n == env.getModuleIdxFor? c.name
          | _, _ => false
        | none => false
      if helper then helpers := helpers + 1
      if c.isUnsafe || (c.isPartial && !helper) || (env.find? c.name).isNone then
        logError m!"Invalid kernel declaration {c.name} in {mod.module}"
        failures := failures + 1
      -- Several modules may export different proof terms under the
      -- same generated name. Inspect every body before looking up names.
      for dep in c.getUsedConstantsAsSet do
        deps := deps.insert dep
      for ax in ← collectAxioms c.name do
        used := used.insert ax
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          if failures < 20 then
            logError m!"{mod.module} declaration {c.name} depends on {ax}"
          failures := failures + 1
  -- Walk the actual dependency graph as a second check, independently
  -- of the precomputed axiom sets associated with imported names.
  let mut seen : NameSet := {}
  let mut todo := deps.toList
  let mut reached : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.toKernelEnv.find? name |
      throwError m!"Missing declaration {name}"
    if info matches .axiomInfo _ then
      reached := reached.insert name
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError m!"Unexpected logical dependency in proof bodies {name}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  unless reached.toArray.qsort Name.lt == used.toArray.qsort Name.lt do
    throwError m!"Direct and cached audits disagree"
  if proofs == 0 || failures != 0 then
    throwError m!"Project audit failed with {proofs} theorem declarations and {failures} violations"
  logInfo m!"Audited {decls} declarations in {modules} modules, including {proofs} theorems and {privateDecls} private declarations."
  logInfo m!"Included {helpers} recursive runtime helpers with checked definitions."
  logInfo m!"Traversed {seen.size} dependencies from all project declaration bodies."
  logInfo m!"Project axioms {used.toArray.qsort Name.lt}"
