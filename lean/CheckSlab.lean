import ColoringTriangleFree.NumChecker

open ColoringTriangleFree.Num

/-- Test driver: `checkslab l₀ l₁` runs `slabOK` on the slabs `l₀ … l₁-1` and prints the time. -/
def main (args : List String) : IO UInt32 := do
  let a := (args.getD 0 "0").toNat!
  let b := (args.getD 1 "1").toNat!
  let mut ok := true
  for l in List.range' a (b - a) do
    let t0 ← IO.monoMsNow
    let r := slabOK l
    let t1 ← IO.monoMsNow
    IO.println s!"slab {l}: {r} ({t1 - t0} ms)"
    if !r then ok := false
  return if ok then 0 else 1
