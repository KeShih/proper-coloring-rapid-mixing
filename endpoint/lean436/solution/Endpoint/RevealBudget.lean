import Endpoint.ScheduleParams

/-! # Uniform numerical thresholds for an intermediate palette -/

namespace Endpoint

/-- The logarithmic threshold enforces a fixed palette cutoff and
makes the exponential errors as small as the two algebraic errors. -/
theorem reveal_budget {δ : ℝ} (hd : 0 < δ) (q₀ r : ℕ) :
    ∃ K : ℕ, ∀ n q : ℕ, 1 ≤ n → K * Real.log ((n : ℝ) + 1) ≤ q →
      q₀ ≤ q ∧ ∀ x y : ℝ, x ≤ 1 / ((n : ℝ) + 1) ^ (r+2) →
        y ≤ 1 / ((n : ℝ) + 1) ^ (r+2) →
        x + y + n * Real.exp (-δ * q) ≤ 1 / ((n : ℝ) + 1) ^ r := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_ge (max (q₀ / Real.log 2) (((r+3 : ℕ) : ℝ) / δ))
  refine ⟨K, ?_⟩
  intro n q hn hq
  let N := (n : ℝ) + 1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 2 ≤ N := by unfold N; linarith
  have hn0 : 0 < N := by linarith
  have hlog := Real.log_le_log (by norm_num) hN
  constructor
  · have h₀ := (div_le_iff₀ hl).mp (max_le_iff.mp hK).1
    exact_mod_cast h₀.trans ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg K)).trans hq)
  intro x y hx hy
  have h₁ := (div_le_iff₀ hd).mp (max_le_iff.mp hK).2
  have hz : Real.exp (-δ * q) ≤ 1 / N ^ (r+3) := by
    rw [one_div, ← Real.exp_log (by positivity : 0 < N ^ (r+3)), ← Real.exp_neg,
      Real.log_pow, Real.exp_le_exp]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (hl.le.trans hlog)
    have h₃ := mul_le_mul_of_nonneg_left hq hd.le
    change δ * (K * Real.log N) ≤ _ at h₃
    linarith
  have htail : n * Real.exp (-δ * q) ≤ 1 / N ^ (r+2) := by
    refine (mul_le_mul (show (n:ℝ) ≤ N by unfold N; linarith) hz
      (Real.exp_pos _).le hn0.le).trans_eq ?_
    rw [show r+3 = (r+2)+1 from rfl, pow_succ]
    field_simp
  have hcmp : (1:ℝ) / N ^ (r+2) + 1 / N ^ (r+2) + 1 / N ^ (r+2) ≤ 1 / N ^ r := by
    rw [pow_add]
    field_simp
    nlinarith
  exact (add_le_add (add_le_add hx hy) htail).trans hcmp

end Endpoint
