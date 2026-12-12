import ColoringFiveQuarters.Defs

/-! # Uniform error budget for the union over colors -/

namespace Endpoint.Sweep

/-- Increase the approximation power by three to pay for the union over
colors and the source vertices. The logarithmic threshold absorbs the
exponential moment constant uniformly in the number of vertices. -/
theorem union_budget {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (r : ℕ) :
    ∃ K J : ℕ, ∀ n q : ℕ, 0 < n → q ≤ 2*n →
      (K : ℝ) * Real.log ((n : ℝ) + 1) ≤ q →
      (q : ℝ) * ((n : ℝ) * Real.exp (C - c*q) + 1 / ((n : ℝ) + 1)^J) ≤
        1 / ((n : ℝ) + 1)^r := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_ge ((((r+3 : ℕ) : ℝ) + C / Real.log 2) / c)
  refine ⟨K, r + 3, ?_⟩
  intro n q hn hq hlog
  let N := (n : ℝ) + 1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 2 ≤ N := by unfold N; linarith
  have hp : 0 < N := by linarith
  have h₂ : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have h₃ : C ≤ C / Real.log 2 * Real.log N := by
    exact le_trans (div_mul_cancel₀ C hl.ne').symm.le
      (mul_le_mul_of_nonneg_left h₂ (div_nonneg hC hl.le))
  have htail : Real.exp (C - c*q) ≤ 1 / N^(r+3) := by
    rw [one_div, ← Real.exp_log (by positivity : 0 < N^(r+3)), ← Real.exp_neg,
      Real.log_pow, Real.exp_le_exp]
    have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hK) (hl.le.trans h₂)
    change (K : ℝ) * Real.log N ≤ q at hlog
    linarith only [h₃, h₄, mul_le_mul_of_nonneg_left hlog hc.le]
  have hq' : (q : ℝ) ≤ N^2 := by
    have hq'' : (q : ℝ) ≤ 2 * n := by exact_mod_cast hq
    unfold N
    nlinarith [sq_nonneg (n : ℝ)]
  calc
    _ ≤ N^2 * ((n : ℝ) * (1 / N^(r+3)) + 1 / N^(r+3)) :=
      mul_le_mul hq' (add_le_add_left (mul_le_mul_of_nonneg_left htail
        (Nat.cast_nonneg _)) _) (by positivity) (by positivity)
    _ = _ := by
      change _ = 1 / N^r
      rw [← add_one_mul, pow_add]
      change N^2 * (N * (1 / (N ^ r * N ^ 3))) = _
      field_simp

end Endpoint.Sweep
