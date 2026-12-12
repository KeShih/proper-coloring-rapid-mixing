import Endpoint.VisitPrices

/-! # Summing the record bound over the time of a visit -/

namespace Endpoint.RecordCost

/-- The history factor fits the same exponent as the sum of the records. -/
theorem history_bound {n D L : ℕ} {c r C4 a : ℝ}
    (hL : (L : ℝ) ≤ r * Real.log ((n : ℝ) + 1)) :
    Real.exp ((1 + C4) * L / a) ≤ ((n : ℝ) + 1) ^ VisitPrices.R D c r C4 a := by
  have h1 : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [show (1 + C4) * L / a = (1 + C4) / a * L by ring]
  exact (VisitPrices.exp_bound h1 hL _).trans (pow_le_pow_right₀ h1 (le_max_right _ _))

/-- Apply the polynomial record bound at each time up to the setup length.
The nonnegative weight `w` represents the mass of one colouring. -/
theorem visits_bound {n q D L : ℕ} {c r C4 a w : ℝ} {g : ℕ → ℝ}
    (hn : 0 < n) (hq : q ≤ 2 * n) (hL : (L : ℝ) ≤ r * Real.log ((n : ℝ) + 1))
    (hw : 0 ≤ w)
    (hg : ∀ τ ≤ 4 * n + 1, g τ ≤ ((n : ℝ) + 1) ^ D * Real.exp (c * L)) :
    2 * ((n : ℝ) * q) * w * (((4 * n : ℕ) : ℝ) + 1) *
        (∑ τ ∈ Finset.range (4 * n + 1 + 1), g τ) ≤
      ((n : ℝ) + 1) ^ VisitPrices.R D c r C4 a * w := by
  have hpow : (((n + 1) ^ D : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ (D + 6) := by
    push_cast
    exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by omega)
  have hcost := (VisitPrices.bounds_of_tags (C4 := C4) (a := a) hn hq hpow
    (le_refl (Real.exp (c * L))) hL).1
  have hsum : (∑ τ ∈ Finset.range (4 * n + 1 + 1), g τ) ≤
      (6 * (n : ℝ) + 2) * ((((n + 1) ^ D : ℕ) : ℝ) * (2 * Real.exp (c * L))) := by
    calc
      _ ≤ ∑ _τ ∈ Finset.range (4 * n + 1 + 1), ((n : ℝ) + 1) ^ D * Real.exp (c * L) :=
        Finset.sum_le_sum fun τ hτ => hg τ (Nat.le_of_lt_succ (Finset.mem_range.mp hτ))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
        have he := Real.exp_pos (c * L)
        gcongr <;> linarith
  refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcost hw)
  ring

end Endpoint.RecordCost
