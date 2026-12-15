import LeanExport.Basic

/-!
Export all theorem roots in the merged project environment with Lean 4.36.
This is a producer of input for Lake. It delivers no kernel verdict.
Repeated names have one value in a merged environment. The separate
source replay checks the repeated proof bodies in the pinned release.
-/

open Lean

private def fromProject (n : Name) : Bool :=
  [`AllSources, `Claims, `Announcement, `Optimal, `Potts, `NoSpare, `SpareOne,
   `Endpoint, `ColoringFiveQuarters, `ColoringTriangleFree].any (·.isPrefixOf n)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `AllSources}] {}
  let mut modules := 0
  let mut roots : List Name := []
  for m in env.header.moduleNames do
    if fromProject m then modules := modules + 1
  unless modules == 1107 do
    throw (IO.userError s!"Unexpected module count {modules}")
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless fromProject env.header.moduleNames[idx.toNat]! do continue
    if info matches .axiomInfo _ then
      throw (IO.userError s!"Unexpected project axiom at {name}")
    if info.isTheorem then roots := name :: roots
  if roots.isEmpty then throw (IO.userError "No project theorems")
  IO.eprintln s!"Selected {roots.length} theorem roots in {modules} project modules."
  let builtins := [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``propext, ``Quot.sound,
    ``Classical.choice, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
    ``Nat.shiftRight, ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String,
    ``String.mk, ``Char, ``optParam, ``autoParam, ``semiOutParam, ``outParam]
  LeanExport.dumpEnv env (some (builtins ++ roots))
