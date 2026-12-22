import Mathlib

/-! Heating positive matrices after choosing a constant reference column. -/

namespace Rising.MatrixHeat
noncomputable section

/-- Elementary tangent-line bound for the logarithm, in multiplied form for
`q * (log p - log q) ≤ p - q` for positive `p, q`. -/
private theorem mh_log_sub_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    q * (Real.log p - Real.log q) ≤ p - q := by
  have h1 := Real.add_one_le_exp (Real.log p - Real.log q)
  have h2 : Real.exp (Real.log p - Real.log q) * q = p := by
    have e : Real.exp (Real.log p - Real.log q) * Real.exp (Real.log q) = p := by
      rw [← Real.exp_add, sub_add_cancel, Real.exp_log hp]
    rw [Real.exp_log hq] at e
    exact e
  have h3 := mul_le_mul_of_nonneg_left h1 hq.le
  linarith

/-- Positivity of a heated entry. -/
theorem mh_heat_pos {x c t : ℝ} (hx : 0 < x) (hc : 0 < c) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) * x + t * c := by
  by_cases h : t = 1
  · rw [h]
    linarith
  · have h' : t < 1 := lt_of_le_of_ne ht1 h
    have e1 : 0 < (1 - t) * x := mul_pos (by linarith) hx
    have e2 : 0 ≤ t * c := mul_nonneg ht hc.le
    linarith

/-- A ratio contracted by the same constant added to two positive matrix entries. -/
theorem affine_log {x y c t : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log (((1 - t) * x + t * c) / ((1 - t) * y + t * c)) ≤
      (1 - c * t) * Real.log (x / y) := by
  have hx0 : 0 < x := lt_of_lt_of_le hy hyx
  have h1t : 0 ≤ 1 - t := by linarith
  have htc : 0 ≤ t * c := mul_nonneg ht hc.le
  have hX : 0 < (1 - t) * x + t * c := mh_heat_pos hx0 hc ht ht1
  have hY : 0 < (1 - t) * y + t * c := mh_heat_pos hy hc ht ht1
  have hX1 : (1 - t) * x + t * c ≤ 1 := by
    have e1 := mul_le_mul_of_nonneg_left hx h1t
    have e2 := mul_le_mul_of_nonneg_left hc1 ht
    linarith
  have hl : Real.log y ≤ Real.log x := Real.log_le_log hy hyx
  rw [Real.log_div hX.ne' hY.ne', Real.log_div hx0.ne' hy.ne']
  -- tangent line of log at Y/X, evaluated at y/x (multiplied by x*Y)
  have h1 := mh_log_sub_le (mul_pos hy hX) (mul_pos hx0 hY)
  rw [Real.log_mul hy.ne' hX.ne', Real.log_mul hx0.ne' hY.ne'] at h1
  -- tangent line of log at Y/X, evaluated at 1 (multiplied by Y)
  have h2 := mh_log_sub_le hX hY
  have h1' := mul_le_mul_of_nonneg_left h1 h1t
  have h2' := mul_le_mul_of_nonneg_left h2 htc
  -- two-point Jensen, multiplied by X * Y
  have hsum : ((1 - t) * y + t * c) * ((1 - t) * x * (Real.log y - Real.log x) -
      ((1 - t) * x + t * c) *
        (Real.log ((1 - t) * y + t * c) - Real.log ((1 - t) * x + t * c))) ≤ 0 := by
    linarith
  have key : (1 - t) * x * (Real.log y - Real.log x) -
      ((1 - t) * x + t * c) *
        (Real.log ((1 - t) * y + t * c) - Real.log ((1 - t) * x + t * c)) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos hY hcon
    linarith
  -- The weight comparison uses X * (1 - c t) - (1 - t) x = t c (1 - X) ≥ 0, and log(y/x) ≤ 0
  have h3 : 0 ≤ t * c * (1 - ((1 - t) * x + t * c)) := mul_nonneg htc (by linarith)
  have hl' : 0 ≤ Real.log x - Real.log y := by linarith
  have h4 := mul_nonneg h3 hl'
  have h5 : ((1 - t) * x + t * c) * ((1 - c * t) * (Real.log y - Real.log x) -
      (Real.log ((1 - t) * y + t * c) - Real.log ((1 - t) * x + t * c))) ≤ 0 := by
    linarith
  by_contra hcon
  push Not at hcon
  have h6 : 0 < (1 - c * t) * (Real.log y - Real.log x) -
      (Real.log ((1 - t) * y + t * c) - Real.log ((1 - t) * x + t * c)) := by
    linarith
  have := mul_pos hX h6
  linarith

/-- A corresponding signed log-ratio comparison. -/
theorem log_interval {x y c t l u : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y)
    (hy1 : y ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : l ≤ 0) (hu : 0 ≤ u) (hxy : l ≤ Real.log (x / y) ∧ Real.log (x / y) ≤ u) :
    (1 - c * t) * l ≤ Real.log (((1 - t) * x + t * c) / ((1 - t) * y + t * c)) ∧
    Real.log (((1 - t) * x + t * c) / ((1 - t) * y + t * c)) ≤ (1 - c * t) * u := by
  obtain ⟨hxl, hxu⟩ := hxy
  have h1t : 0 ≤ 1 - t := by linarith
  have hct : 0 ≤ 1 - c * t := by
    have e := mul_le_mul_of_nonneg_left hc1 ht
    linarith
  have hX : 0 < (1 - t) * x + t * c := mh_heat_pos hx hc ht ht1
  have hY : 0 < (1 - t) * y + t * c := mh_heat_pos hy hc ht ht1
  have hlu := mul_le_mul_of_nonneg_left hxu hct
  have hll := mul_le_mul_of_nonneg_left hxl hct
  have hl0 := mul_le_mul_of_nonneg_left hl hct
  have hu0 := mul_le_mul_of_nonneg_left hu hct
  rcases le_total y x with hyx | hxy'
  · have hA := affine_log hy hyx hx1 hc hc1 ht ht1
    have hXY : (1 - t) * y + t * c ≤ (1 - t) * x + t * c := by
      have e := mul_le_mul_of_nonneg_left hyx h1t
      linarith
    have hmono := Real.log_le_log hY hXY
    rw [Real.log_div hX.ne' hY.ne'] at hA ⊢
    rw [Real.log_div hx.ne' hy.ne'] at hA hlu
    constructor
    · linarith
    · linarith
  · have hA := affine_log hx hxy' hy1 hc hc1 ht ht1
    have hXY : (1 - t) * x + t * c ≤ (1 - t) * y + t * c := by
      have e := mul_le_mul_of_nonneg_left hxy' h1t
      linarith
    have hmono := Real.log_le_log hX hXY
    rw [Real.log_div hY.ne' hX.ne', Real.log_div hy.ne' hx.ne'] at hA
    rw [Real.log_div hx.ne' hy.ne'] at hll
    rw [Real.log_div hX.ne' hY.ne']
    constructor
    · linarith
    · linarith

end
end Rising.MatrixHeat

