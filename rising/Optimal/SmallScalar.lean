import Optimal.Base

namespace Optimal

/-- The remainder after subtracting the tangent of `phi` at a positive point. -/
noncomputable def smallDiff (a b : ℝ) := phi a - phi b - (Real.log b + 1) * (a - b)

/-- Applying the logarithm inequality to the square roots controls their distance. -/
lemma smallDiff_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ smallDiff a b := by
  unfold smallDiff phi
  rcases ha.eq_or_lt with h | hp
  · rw [← h, Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hb.le]
    exact le_of_eq (by ring)
  have hs := Real.sqrt_pos.2 hp
  have ht := Real.sqrt_pos.2 hb
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos ht hs)) hs.le
  rw [Real.log_div ht.ne' hs.ne', Real.log_sqrt hb.le, Real.log_sqrt ha,
    sub_mul _ 1, div_mul_cancel₀ _ hs.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hs.le
  rw [mul_assoc, Real.mul_self_sqrt ha] at h'
  linarith only [h', Real.sq_sqrt ha, Real.sq_sqrt hb.le]

lemma smallDiff_lower {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (haM : a ≤ M) (hbM : b ≤ M) :
    (a - b) ^ 2 ≤ 4 * M * smallDiff a b := by
  have hM := hb.trans_le hbM
  have hs : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 4 * M := by
    linarith only [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha,
      Real.sq_sqrt hb.le, haM, hbM]
  calc
    (a - b) ^ 2 = (Real.sqrt a + Real.sqrt b) ^ 2 * (Real.sqrt a - Real.sqrt b) ^ 2 := by
      rw [← mul_pow, ← sq_sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb.le]
    _ ≤ _ := mul_le_mul hs (smallDiff_sqrt ha hb) (sq_nonneg _) (by positivity)

lemma smallDiff_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    b * smallDiff a b ≤ (a - b) ^ 2 := by
  unfold smallDiff phi
  rcases ha.eq_or_lt with h | hp
  · rw [← h]
    exact le_of_eq (by ring)
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hp hb)) hb.le
  rw [Real.log_div hp.ne' hb.ne', sub_mul _ 1, div_mul_cancel₀ _ hb.ne'] at h
  linarith only [mul_le_mul_of_nonneg_right h ha]

end Optimal
