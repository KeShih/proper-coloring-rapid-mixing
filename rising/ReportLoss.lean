import Mathlib
open Finset
namespace Rising.MatrixHeat
noncomputable section

/-- On one fiber of a reported spin, p is the unnormalised mass of each
pair of spins. f is the conditional mean given that pair. r is a report
rate with known minimum d and oscillation at most h. -/
theorem report_fiber {I : Type*} (s : Finset I) (p f r : I → ℝ) {d h : ℝ}
    (hd : 0 < d) (hh : 0 ≤ h)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, d ≤ r i ∧ r i ≤ d+h) :
    (∑ i ∈ s, p i * r i * f i)^2 / (∑ i ∈ s, p i * r i) ≤
      2*d * ((∑ i ∈ s, p i * f i)^2 / (∑ i ∈ s, p i)) +
      2*h^2/d * (∑ i ∈ s, p i * (f i)^2) := by
  -- weighted Cauchy–Schwarz via  ∑ p i (M g i - L)^2 = M (M G - L^2) ≥ 0
  have cs : ∀ g : I → ℝ, 0 < ∑ i ∈ s, p i →
      (∑ i ∈ s, p i * g i)^2 ≤ (∑ i ∈ s, p i) * ∑ i ∈ s, p i * (g i)^2 := by
    intro g hM
    have hexp : ∀ M L : ℝ, ∑ i ∈ s, p i * (M * g i - L)^2 =
        M^2 * ∑ i ∈ s, p i * (g i)^2 - 2 * M * L * ∑ i ∈ s, p i * g i +
          L^2 * ∑ i ∈ s, p i := by
      intro M L
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h0 : 0 ≤ ∑ i ∈ s, p i * ((∑ j ∈ s, p j) * g i - ∑ j ∈ s, p j * g j)^2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
    rw [hexp] at h0
    apply le_of_mul_le_mul_left _ hM
    linarith only [h0]
  -- clearing the denominators on the right-hand side
  have alg : ∀ a b c : ℝ, a ≠ 0 →
      2*d^2*b + 2*(a*(h^2*c)) = (2*d*(b/a) + 2*h^2/d*c) * (d*a) := by
    intro a b c ha
    calc 2*d^2*b + 2*(a*(h^2*c)) = 2*d^2*b*(a*a⁻¹) + 2*a*h^2*c*(d*d⁻¹) := by
          rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hd.ne']; ring
      _ = (2*d*(b/a) + 2*h^2/d*c) * (d*a) := by ring
  have hB : 0 ≤ ∑ i ∈ s, p i * (f i)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have hM0 : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg hp
  have hRHS : 0 ≤ 2*d * ((∑ i ∈ s, p i * f i)^2 / (∑ i ∈ s, p i)) +
      2*h^2/d * (∑ i ∈ s, p i * (f i)^2) :=
    add_nonneg (mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) hM0))
      (mul_nonneg (div_nonneg (by positivity) hd.le) hB)
  rcases hM0.eq_or_lt with hM | hM
  · -- zero total mass: every weight vanishes, so the left side is 0
    have hp0 : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).1 hM.symm
    have hS0 : ∑ i ∈ s, p i * r i * f i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hp0 i hi]
    rw [hS0]
    calc (0:ℝ)^2 / (∑ i ∈ s, p i * r i) = 0 := by simp
      _ ≤ _ := hRHS
  · have hR : d * ∑ i ∈ s, p i ≤ ∑ i ∈ s, p i * r i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by nlinarith [hp i hi, (hr i hi).1]
    have hRpos : 0 < ∑ i ∈ s, p i * r i := lt_of_lt_of_le (mul_pos hd hM) hR
    -- split off the constant part d of the rate
    have hS : ∑ i ∈ s, p i * r i * f i =
        d * ∑ i ∈ s, p i * f i + ∑ i ∈ s, p i * ((r i - d) * f i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    -- the error weights r i - d lie in [0, h]
    have hG : ∑ i ∈ s, p i * ((r i - d) * f i)^2 ≤ h^2 * ∑ i ∈ s, p i * (f i)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h1 : 0 ≤ r i - d := by linarith [(hr i hi).1]
      have h2 : r i - d ≤ h := by linarith [(hr i hi).2]
      have h3 : (r i - d)^2 ≤ h^2 := by nlinarith [h1, h2, hh]
      calc p i * ((r i - d) * f i)^2 = (r i - d)^2 * (p i * (f i)^2) := by ring
        _ ≤ h^2 * (p i * (f i)^2) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (hp i hi) (sq_nonneg _))
    have hE : (∑ i ∈ s, p i * ((r i - d) * f i))^2 ≤
        (∑ i ∈ s, p i) * (h^2 * ∑ i ∈ s, p i * (f i)^2) :=
      (cs (fun i => (r i - d) * f i) hM).trans (mul_le_mul_of_nonneg_left hG hM.le)
    have hS2 : (∑ i ∈ s, p i * r i * f i)^2 ≤
        2*d^2*(∑ i ∈ s, p i * f i)^2 +
          2*((∑ i ∈ s, p i) * (h^2 * ∑ i ∈ s, p i * (f i)^2)) := by
      rw [hS]
      linarith only [sq_nonneg (d * ∑ i ∈ s, p i * f i - ∑ i ∈ s, p i * ((r i - d) * f i)), hE]
    rw [div_le_iff₀ hRpos]
    calc (∑ i ∈ s, p i * r i * f i)^2
        ≤ 2*d^2*(∑ i ∈ s, p i * f i)^2 +
            2*((∑ i ∈ s, p i) * (h^2 * ∑ i ∈ s, p i * (f i)^2)) := hS2
      _ = (2*d * ((∑ i ∈ s, p i * f i)^2 / (∑ i ∈ s, p i)) +
            2*h^2/d * (∑ i ∈ s, p i * (f i)^2)) * (d * ∑ i ∈ s, p i) :=
          alg _ _ _ hM.ne'
      _ ≤ (2*d * ((∑ i ∈ s, p i * f i)^2 / (∑ i ∈ s, p i)) +
            2*h^2/d * (∑ i ∈ s, p i * (f i)^2)) * (∑ i ∈ s, p i * r i) :=
          mul_le_mul_of_nonneg_left hR hRHS

end
end Rising.MatrixHeat
