import ColoringTriangleFree.NumChecker

/-!
# Compiler-checked run of the checker on the slabs `264, …, 267`

GENERATED FILE -- do not edit.  Produced by `lean/scripts/gen_run_modules.py`.

The single declaration of this module is proved by `native_decide`, i.e. by evaluating the checker
of `NumChecker.lean` with the Lean compiler and interpreter.  It is the only place where the
slabs `264–267` of Proposition N depend on that trust (its auxiliary axiom appears in
`#print axioms`).
-/

namespace ColoringTriangleFree.Num

/-- The checker accepts the slabs `I_l`, `264 ≤ l < 268` (all `112²` pairs of types each). -/
theorem slabsOK_run066 : slabsOK 264 268 = true := by native_decide

end ColoringTriangleFree.Num
