import Endpoint.SweepCloseNumerics
import Endpoint.SweepContractTime

/-! # Precision at the contraction stopping round -/

namespace Endpoint.Sweep.Close

/-- Apply the error budget at the actual stopping round, including zero islands. -/
theorem rounds_numerics (r : ℕ) (C : ℝ) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 ≤ σ) :
    ∃ J : ℕ, ∀ {n q N : ℕ} {Z D B : ℝ},
      1 ≤ n → 1 ≤ q → q ≤ 2 * n → N ≤ n → Z = N * (1 + σ * (1 + 2 * q)) →
      0 ≤ D → 0 ≤ B → D ≤ 1 / ((n : ℝ) + 1) ^ J → B ≤ 1 / ((n : ℝ) + 1) ^ J →
      let T := ⌈8 * β⁻¹ * Z * (n : ℝ) * Real.log (2 * (q : ℝ))⌉₊
      T * (n * (2 * Real.sqrt (2 * D) + B) +
        4 * Real.sqrt (C * (q : ℝ) ^ 80 * D)) +
        n * (2 * Real.sqrt (2 * D) + 2 * B) ≤ 1 / ((n : ℝ) + 1) ^ r := by
  obtain ⟨J, h⟩ := numerics r (32 * β⁻¹ * (1 + 4 * σ) + 1) C
  refine ⟨J, ?_⟩
  intro n q N Z D B hn hq hqn hN hZ hD hB hd hb T
  refine h n q T D B hn hqn ?_ hD hB hd hb
  exact (rounds_bound hβ hσ hN hq hqn hZ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (by decide : 4 ≤ 5)) (by positivity))

end Endpoint.Sweep.Close
