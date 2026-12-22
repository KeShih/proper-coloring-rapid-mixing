import Optimal.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Optimal

/-- The tangent of a concave power at one bounds it on the whole nonnegative ray. -/
theorem Clip.tangent {p x : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hx : 0 ≤ x) :
    x ^ p ≤ 1 + p * (x - 1) := by
  have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hp.le hp1
  rwa [show (1 : ℝ) + (x - 1) = x by ring] at h

private theorem tail_tangent {p x M : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hM : 0 < M) :
    x ^ p - M ^ p ≤ M ^ (p - 1) * (p * (x - M)) := by
  have h := Clip.tangent hp hp1 (div_nonneg hx hM.le)
  rw [Real.div_rpow hx hM.le, div_le_iff₀ (Real.rpow_pos_of_pos hM p)] at h
  calc
    x ^ p - M ^ p ≤ (1 + p * (x / M - 1)) * M ^ p - M ^ p := sub_le_sub h le_rfl
    _ = M ^ (p - 1) * (p * (x - M)) := by
      rw [Real.rpow_sub_one hM.ne']
      field_simp
      ring

/-- The clipped power and the upper tail together cost at most the linear term. -/
theorem Clip.scalar {K α ρ m M t : ℝ} (c : Clip K α ρ m M t) {x : ℝ} (hx : 0 ≤ x) :
    ρ * ((max m (min x M)) ^ t - 1) + K * max (x ^ (ρ * t) - M ^ (ρ * t)) 0 ≤
      (ρ * t) * (x - 1) := by
  have hr := mul_pos c.hp c.ht
  have hM := zero_lt_one.trans_le c.hM
  rcases le_total x M with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow hx h hr.le)),
      mul_zero, add_zero, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ c.hp.le
    rcases le_total x m with hxm | hmx
    · rw [max_eq_left hxm]
      linarith only [c.low, mul_nonneg c.ht.le hx]
    · rw [max_eq_right hmx]
      linarith only [Clip.tangent c.ht c.ht1.le hx]
  · rw [min_eq_right h, max_eq_right (c.hm1.trans c.hM),
      max_eq_left (sub_nonneg.mpr (Real.rpow_le_rpow hM.le h hr.le))]
    have hr1 : ρ * t ≤ 1 := mul_le_one₀ c.hp1 c.ht.le c.ht1.le
    have htail : K * (x ^ (ρ * t) - M ^ (ρ * t)) ≤ (ρ * t) * (x - M) := by
      refine (mul_le_mul_of_nonneg_left (tail_tangent hr hr1 hx hM)
        (zero_le_one.trans c.hK)).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hr.le (sub_nonneg.mpr h)) c.high
    linarith only [htail, mul_le_mul_of_nonneg_left (Clip.tangent c.ht c.ht1.le hM.le) c.hp.le]

end Optimal
