import ColoringTriangleFree.NumChecker

/-!
# Compiler-checked run of the checker on the slabs `588, …, 591`

GENERATED FILE -- do not edit.  Produced by `lean/scripts/gen_run_modules.py`.

The single declaration of this module is proved by `native_decide`, i.e. by evaluating the checker
of `NumChecker.lean` with the Lean compiler and interpreter.  It is the only place where the
slabs `588–591` of Proposition N depend on that trust (its auxiliary axiom appears in
`#print axioms`).
-/

namespace ColoringTriangleFree.Num

/-- The checker accepts the slabs `I_l`, `588 ≤ l < 592` (all `112²` pairs of types each). -/
theorem slabsOK_run147 : slabsOK 588 592 = true := by native_decide

end ColoringTriangleFree.Num
