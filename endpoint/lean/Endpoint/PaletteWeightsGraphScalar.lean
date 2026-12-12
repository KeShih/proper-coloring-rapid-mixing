import Endpoint.PaletteWeightsFixed

/-! # Scalar estimates for the weighted palette sum -/

namespace Endpoint.PaletteFloor

theorem island_scalar {A r : ℝ} (hr : 1 ≤ r) : A * attenuate (A - r) ≤ 2 * r := by
  rw [attenuate, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (max (A - r) 0)
  have he : 1 ≤ Real.exp (max (A - r) 0) := by linarith [le_max_right (A - r) 0]
  linarith [le_max_left (A - r) 0, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr he)]

theorem site_scalar {A q d B χ : ℝ} (hq : 0 < q) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hχ : χ * q ≤ 100 * d) (hA : A ≤ q) :
    attenuate (A - B * χ * q) * A / q ≤
      200 * B * (attenuate (A - B * χ * q) * d / q) + Real.exp (-(B * χ * q)) := by
  have hw := attenuate_pos (A - B * χ * q)
  by_cases h : A ≤ 2 * (B * χ * q)
  · have ha : A ≤ 200 * B * d := by linarith [mul_le_mul_of_nonneg_left hχ hB]
    apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hw.le) hq.le).trans_eq ?_
    ring
  · apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ attenuate (A - B * χ * q) :=
        (div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left hA hw.le)
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [le_max_left (A - B * χ * q) 0])

end Endpoint.PaletteFloor
