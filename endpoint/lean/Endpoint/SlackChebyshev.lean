import ColoringFiveQuarters.Defs

/-! # Oppositely ordered sums and polynomial growth -/

open Finset

namespace Endpoint.Slack

theorem anti_sum {W : Type*} (s : Finset W) (w r : W → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, (w i - w j) * (r i - r j) ≤ 0) :
    (s.card : ℝ) * ∑ i ∈ s, w i * r i ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, r i) := by
  have hp (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      w i * r i + w j * r j ≤ w i * r j + w j * r i := by
    linear_combination h i hi j hj
  have H := sum_le_sum fun i hi => sum_le_sum fun j hj => hp i hi j hj
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul] at H
  linarith

private theorem growth_power (m : ℝ) (hm : 1 ≤ m) (k : ℕ) :
    k * (m - 1) ^ k ≤ m * (m ^ k - (m - 1) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)
      (pow_nonneg (sub_nonneg.mpr hm) k)
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linear_combination mul_le_mul_of_nonneg_left ih (zero_le_one.trans hm) + h

theorem growth (m d : ℕ) (hm : 0 < m) :
    (2 * d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (2*d) ≤
      (m : ℝ) * ((m : ℝ) ^ (2*d) - ((m - 1 : ℕ) : ℝ) ^ (2*d)) := by
  have hn : 1 ≤ m := hm
  rw [Nat.cast_sub hn, Nat.cast_one]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    growth_power m (by exact_mod_cast hn) (2*d)

end Endpoint.Slack
