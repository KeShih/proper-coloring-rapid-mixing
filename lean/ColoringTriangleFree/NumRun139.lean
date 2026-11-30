import ColoringTriangleFree.NumChecker

/-!
# Compiler-checked run of the checker on the slabs `556, …, 559`

GENERATED FILE -- do not edit.  Produced by `lean/scripts/gen_run_modules.py`.

The single declaration of this module is proved by `native_decide`, i.e. by evaluating the checker
of `NumChecker.lean` with the Lean compiler and interpreter.  It is the only place where the
slabs `556–559` of Proposition N depend on that trust (its auxiliary axiom appears in
`#print axioms`).
-/

namespace ColoringTriangleFree.Num

/-- The checker accepts the slabs `I_l`, `556 ≤ l < 560` (all `112²` pairs of types each). -/
theorem slabsOK_run139 : slabsOK 556 560 = true := by native_decide

end ColoringTriangleFree.Num
