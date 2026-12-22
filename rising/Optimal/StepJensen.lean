import Optimal.Base
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Finset ColoringFiveQuarters

namespace Optimal

/-- Jensen's inequality for the uniform measure, including the empty support. -/
lemma ent_nonneg {α : Type*} {T : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ T, 0 ≤ f x) : 0 ≤ ent T f := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [ent, finE, phi]
  apply sub_nonneg.mpr
  have hcard : 0 < ∑ _ ∈ T, (1 : ℝ) := by simp [card_pos.mpr hT]
  have h := Real.convexOn_mul_log.map_centerMass_le (p := f)
    (fun _ _ => zero_le_one) hcard hf
  simpa [centerMass, finE, phi, div_eq_inv_mul, Function.comp_def] using h

end Optimal
