import Endpoint.DrawEstimateMean

/-! # Uniform multipliers from the denominator floor -/

open Finset
open scoped Classical
namespace Endpoint.Masks

noncomputable def productC (c R : ℝ) := 48 * R * (1 + 2*R/c)^16 / c^2

theorem bounded_product {c q R a z : ℝ} {b : ℕ → ℝ} {j : ℕ}
    (hc : 0 < c) (hq : 0 < q) (hR : 0 ≤ R)
    (ha : a ≤ 12*q) (hZ : c*q/2 ≤ z) (hj : j < 8)
    (hl : ∀ k, 0 ≤ b k) (hb : ∀ k, b k ≤ R*q) :
    b j * a * (remainder b z j / z)^2 ≤ productC c R := by
  have hz : 0 < z := lt_of_lt_of_le (by positivity : 0 < c*q/2) hZ
  have hf (k : ℕ) : |1 - b k / z| ≤ 1 + 2*R/c := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_nonneg (div_nonneg (hl k) hz.le)]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ R*q/(c*q/2) := div_le_div₀ (by positivity) (hb k) (by positivity) hZ
      _ = _ := by field_simp
  have hp : |remainder b z j| ≤ (1+2*R/c)^8 := by
    rw [remainder, Finset.abs_prod]
    refine (prod_le_prod₀ (fun k _ => abs_nonneg _) (fun k _ => hf k)).trans ?_
    rw [prod_const,card_range]
    exact pow_le_pow_right₀ (by simpa using show 0 ≤ 2*R/c by positivity) hj.le
  have hdiv : |remainder b z j / z| ≤ (1+2*R/c)^8 / (c*q/2) := by
    rw [abs_div,abs_of_pos hz]
    exact div_le_div₀ (by positivity) hp (by positivity) hZ
  calc
    _ ≤ R*q * (12*q) * (((1+2*R/c)^8 / (c*q/2))^2) := by
      apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
      · exact (mul_le_mul_of_nonneg_left ha (hl j)).trans
          (mul_le_mul_of_nonneg_right (hb j) (by positivity))
      · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiv 2
    _ = _ := by unfold productC; field_simp; ring

end Endpoint.Masks
