import Endpoint.VisitPrices

namespace Endpoint.RecordCost

/-- Combine the number of tags with the cost of both orientations of each tag. -/
theorem of_tags {n q k tags L : ℕ} {c M : ℝ} (hn : 0 < n) (hq : q ≤ 2 * n)
    (htags : (tags : ℝ) ≤ (q : ℝ) ^ 2 * n * ((n : ℝ) + 1) ^ k)
    (hM : M ≤ Real.exp (c * L)) :
    (tags : ℝ) * (2 * M) ≤ ((n : ℝ) + 1) ^ (k + 7) * Real.exp (c * L) := by
  have h₂ : 2 ≤ (n : ℝ) + 1 := by
    have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc
    _ ≤ (tags : ℝ) * (2 * Real.exp (c * L)) := by gcongr
    _ ≤ ((n : ℝ) + 1) ^ (k + 6) * (((n : ℝ) + 1) * Real.exp (c * L)) :=
      mul_le_mul (VisitPrices.tags_bound hq htags)
        (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_succ]

end Endpoint.RecordCost
