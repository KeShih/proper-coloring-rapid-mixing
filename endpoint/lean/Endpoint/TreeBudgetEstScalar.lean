import Endpoint.ScoreCost

/-! # Size and variation of a multiplier with a clipped denominator -/

open Finset
noncomputable section
namespace Endpoint.Masks

private def scale (a L : ℝ) := 1 + 1 / a + L / a ^ 2 + (L / a + (L / a) ^ 2) + L / a

def multiplierConst (a L : ℝ) (n : ℕ) := scale a L ^ n

variable {a L q m : ℝ}

private lemma scale_one (ha : 0 < a) (hL : 0 ≤ L) : 1 ≤ scale a L := by
  unfold scale
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
      (by positivity)) (by positivity)

lemma multiplierConst_nonneg (n : ℕ) (ha : 0 < a) (hL : 0 ≤ L) :
    0 ≤ multiplierConst a L n :=
  pow_nonneg (zero_le_one.trans (scale_one ha hL)) _

private lemma product_change {x y u v A B D E : ℝ}
    (hu : |u| ≤ A) (hy : |y| ≤ B) (hx : |x - y| ≤ D) (hv : |u - v| ≤ E) :
    |x * u - y * v| ≤ D * A + B * E := by
  rw [show x * u - y * v = (x-y) * u + y * (u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx hu (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hy hv (abs_nonneg _) ((abs_nonneg _).trans hy))

private lemma denominator_change {z w : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hz : a*q ≤ z) (hw : a*q ≤ w) (hd : |z - w| ≤ L*m) :
    |1 / z - 1 / w| ≤ (L / a^2) / q^2 * m := by
  have h : 0 < a*q := mul_pos ha hq
  have hz' := h.trans_le hz
  have hw' := h.trans_le hw
  calc
    _ = |z-w| / (z*w) := by
      rw [div_sub_div _ _ hz'.ne' hw'.ne', one_mul, mul_one, abs_div, abs_sub_comm,
        abs_of_pos (mul_pos hz' hw')]
    _ ≤ L*m / (a*q * (a*q)) :=
      div_le_div₀ ((abs_nonneg _).trans hd) hd (by positivity) (mul_le_mul hz hw h.le hz'.le)
    _ = _ := by ring

private lemma factor_bounds {x y z w : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hz : a*q ≤ z) (hw : a*q ≤ w) (hd : |z - w| ≤ L*m)
    (hx : 0 ≤ x ∧ x ≤ L*q) (hy : 0 ≤ y ∧ y ≤ L*q) (hxy : |x - y| ≤ L*m) :
    |1 - x / z| ≤ 1 + L/a ∧
    |(1 - x / z) - (1 - y / w)| ≤ (L/a + (L/a)^2) / q * m := by
  have hz' : 0 < z := (mul_pos ha hq).trans_le hz
  have hzinv : |1/z| ≤ 1 / (a*q) := by
    rw [abs_of_pos (by positivity : 0 < 1/z)]
    exact one_div_le_one_div_of_le (by positivity) hz
  constructor
  · refine (abs_sub _ _).trans ?_
    rw [abs_one,abs_of_nonneg (div_nonneg hx.1 hz'.le)]
    exact add_le_add le_rfl ((div_le_div₀ (hx.1.trans hx.2) hx.2 (by positivity) hz).trans_eq
      (by field_simp))
  · rw [sub_sub_sub_cancel_left, abs_sub_comm, div_eq_mul_one_div x, div_eq_mul_one_div y]
    have hy' : |y| ≤ L*q := by rw [abs_of_nonneg hy.1]; exact hy.2
    exact (product_change hzinv hy' hxy (denominator_change ha hq hz hw hd)).trans_eq
      (by field_simp)

variable {Y : Type*} [Fintype Y]

private lemma advance (u : ℕ → Y → ℝ) (z : ℝ) (k : ℕ) :
    multiplier u z (k+1) = multiplier u z k * (1 - total u k / z) := by
  rw [multiplier, multiplier, remainder, remainder, prod_range_succ, div_mul_eq_mul_div]

private lemma prefix_bound (u v : ℕ → Y → ℝ) {z w : ℝ} (ha : 0 < a)
    (hL : 0 ≤ L) (hq : 0 < q) (hm : 0 ≤ m)
    (hz : a*q ≤ z) (hw : a*q ≤ w) (hd : |z - w| ≤ L*m)
    (j : ℕ)
    (hu : ∀ k < j, 0 ≤ total u k ∧ total u k ≤ L*q)
    (hv : ∀ k < j, 0 ≤ total v k ∧ total v k ≤ L*q)
    (hdiff : ∀ k < j, |total u k - total v k| ≤ L*m) :
    |multiplier u z j| ≤ scale a L ^ (j+1) / q ∧
    |multiplier u z j - multiplier v w j| ≤ scale a L ^ (j+1) / q^2 * m := by
  have hzero : 0 ≤ scale a L := zero_le_one.trans (scale_one ha hL)
  have hr : 0 ≤ L / a := by positivity
  have hr' : 0 ≤ L / a ^ 2 := by positivity
  have hs : 0 ≤ 1 / a := by positivity
  have hr2 := sq_nonneg (L / a)
  induction j with
  | zero =>
    simp only [multiplier, remainder, range_zero, prod_empty, zero_add, pow_one]
    constructor
    · have hz' := (mul_pos ha hq).trans_le hz
      rw [abs_of_pos (by positivity : 0 < 1/z)]
      refine (one_div_le_one_div_of_le (mul_pos ha hq) hz).trans ?_
      rw [show 1 / (a*q) = 1/a/q by ring]
      exact div_le_div_of_nonneg_right (by unfold scale; linarith) hq.le
    · refine (denominator_change ha hq hz hw hd).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by unfold scale; linarith) (sq_nonneg q)) hm
  | succ j ih =>
    obtain ⟨hval, hdelta⟩ := ih (fun k hk => hu k (by omega))
      (fun k hk => hv k (by omega)) (fun k hk => hdiff k (by omega))
    have hk := Nat.lt_succ_self j
    obtain ⟨hu', hd'⟩ := factor_bounds ha hq hz hw hd (hu j hk) (hv j hk) (hdiff j hk)
    have hv' := (factor_bounds ha hq hw hz ((abs_sub_comm w z).trans_le hd)
      (hv j hk) (hu j hk) ((abs_sub_comm _ _).trans_le (hdiff j hk))).1
    rw [advance u, advance v, pow_succ _ (j+1)]
    constructor
    · rw [abs_mul]
      refine (mul_le_mul hval hu' (abs_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div]
      gcongr
      unfold scale
      linarith
    · rw [abs_sub_comm]
      have hc := product_change hv' hval ((abs_sub_comm _ _).trans_le hdelta)
        ((abs_sub_comm _ _).trans_le hd')
      refine hc.trans ?_
      let R := 1 + L / a + (L / a + (L / a)^2)
      have hR : R ≤ scale a L := by unfold R scale; linarith
      refine le_trans (b := scale a L ^ (j+1) * R / q^2 * m) ?_ (by gcongr)
      unfold R
      exact le_of_eq (by ring)

/-- No comparison is required at the currently sampled index. -/
theorem multiplier_bounds (u v : ℕ → Y → ℝ) {j n : ℕ}
    (ha : 0 < a) (hL : 0 ≤ L) (hq : 0 < q) (hm : 0 ≤ m) (hj : j < n)
    (hu : ∀ k ≤ n, 0 ≤ total u k ∧ total u k ≤ L*q)
    (hv : ∀ k ≤ n, 0 ≤ total v k ∧ total v k ≤ L*q)
    (hd : ∀ k, k < j ∨ k = n → |total u k - total v k| ≤ L*m) :
    |multiplier u (max (total u n) (a*q)) j| ≤ multiplierConst a L n / q ∧
    |multiplier u (max (total u n) (a*q)) j - multiplier v (max (total v n) (a*q)) j| ≤
      multiplierConst a L n / q^2 * m := by
  have hd' : |max (total u n) (a*q) - max (total v n) (a*q)| ≤ L*m := by
    have h := abs_le.mp (hd n (.inr rfl))
    rw [abs_le]
    rcases le_total (total u n) (a*q) with h₁|h₁ <;>
      rcases le_total (total v n) (a*q) with h₂|h₂ <;>
      simp only [max_eq_left, max_eq_right, h₁, h₂] <;>
      constructor <;> linarith [mul_nonneg hL hm]
  have h := prefix_bound u v ha hL hq hm (le_max_right _ _) (le_max_right _ _) hd' j
    (fun k hk => hu k (by omega)) (fun k hk => hv k (by omega))
    (fun k hk => hd k (.inl hk))
  have hc : scale a L ^ (j+1) ≤ multiplierConst a L n := pow_le_pow_right₀ (scale_one ha hL) hj
  exact ⟨h.1.trans (div_le_div_of_nonneg_right hc hq.le),
    h.2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg q)) hm)⟩

end Endpoint.Masks
end
