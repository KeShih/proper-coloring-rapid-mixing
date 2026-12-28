import Proofs.EstZero

/-!
# Est: positivity of the estimator output

The non-monadic positivity infrastructure for target (2) `output_sign`:
`θ`, `blankWeight` are positive; `sumFactors`, `correction` are nonnegative;
`target ∈ [0,1]` and `schedule`, `siteSum` are nonnegative/positive on the
adjacent pairs that actually occur.  The monadic `median`/`output`
nonnegativity is assembled in `EstSign` below from a generic `Draw`-positivity
lemma.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable (s : Estimator.Setup)

/-- `θ > 0`. -/
theorem theta_pos (hη : 0 < s.η) : 0 < s.θ := by
  unfold Estimator.Setup.θ
  apply div_pos hη
  positivity

/-- The blank weight is strictly positive. -/
theorem blankWeight_pos (hη : 0 < s.η) : 0 < s.blankWeight := by
  unfold Estimator.Setup.blankWeight
  apply div_pos
  · exact mul_pos hη (theta_pos s hη)
  · positivity

/-- Each weight of a hard edge is nonnegative, so `sumFactors` is nonnegative. -/
theorem sumFactors_nonneg (hf : s.g.factors) (C : Finset (Fin s.g.n)) :
    0 ≤ s.sumFactors C := by
  unfold Estimator.Setup.sumFactors
  apply Finset.sum_nonneg
  intro e he
  exact beta_nonneg_of_hard hf (Finset.mem_filter.mp he).1

/-- The correction factor is a product of nonnegative terms. -/
theorem correction_nonneg (hf : s.g.factors) : 0 ≤ s.correction := by
  unfold Estimator.Setup.correction
  apply Finset.prod_nonneg
  intro C _
  exact mul_nonneg (by positivity) (sumFactors_nonneg s hf C)

/-- On an edge the target activity is nonnegative. -/
theorem target_nonneg (hf : s.g.factors) {i j : Fin s.g.n}
    (hadj : s.g.graph.Adj i j) : 0 ≤ s.target i j := by
  unfold Estimator.Setup.target
  split
  · exact zero_le_one
  · exact (hf i j hadj).2.1

/-- On an edge the target activity is at most one. -/
theorem target_le_one (hf : s.g.factors) {i j : Fin s.g.n}
    (hadj : s.g.graph.Adj i j) : s.target i j ≤ 1 := by
  unfold Estimator.Setup.target
  split
  · exact le_refl 1
  · exact (hf i j hadj).2.2

/-- The stage interpolation weight is nonnegative. -/
theorem u_nonneg (j : ℕ) : 0 ≤ s.u j := by
  unfold Estimator.Setup.u
  apply div_nonneg
  · have : (1 : ℚ) ≤ (2 : ℚ) ^ (s.k - j) := one_le_pow₀ (by norm_num)
    linarith
  · have : (1 : ℚ) ≤ (2 : ℚ) ^ s.k := one_le_pow₀ (by norm_num)
    linarith

/-- The schedule value on an occurring (adjacent) pair is nonnegative. -/
theorem schedule_nonneg (hf : s.g.factors) (v : Fin s.g.n) (j : ℕ)
    {w : Fin s.g.n} (hadj : s.g.graph.Adj v w) : 0 ≤ s.schedule v j v w := by
  rw [Estimator.Setup.schedule]
  split_ifs with h1 h2
  · exact target_nonneg s hf hadj
  · have h0 : 0 ≤ s.target v w := target_nonneg s hf hadj
    have hle : s.target v w ≤ 1 := target_le_one s hf hadj
    have : 0 ≤ (1 - s.target v w) * s.u j :=
      mul_nonneg (by linarith) (u_nonneg s j)
    linarith
  · exact zero_le_one

/-- Each site sum is strictly positive (dominated below by the blank weight). -/
theorem siteSum_pos (hf : s.g.factors) (hη : 0 < s.η) (v : Fin s.g.n) (j : ℕ)
    (x : Fin s.g.n → ℕ) : 0 < s.siteSum v j x := by
  unfold Estimator.Setup.siteSum
  apply add_pos_of_pos_of_nonneg (blankWeight_pos s hη)
  apply Finset.sum_nonneg
  intro c _
  apply Finset.prod_nonneg
  intro w hw
  have hadj : s.g.graph.Adj v w := by
    have := (Finset.mem_inter.mp hw).1
    simpa [nbr] using this
  split
  · exact schedule_nonneg s hf v j hadj
  · exact zero_le_one

end Forest.Est
