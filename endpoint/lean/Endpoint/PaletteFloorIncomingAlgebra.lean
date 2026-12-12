import Endpoint.PaletteFloorIncomingLargeDefs

/-! # Combining the costs of the incoming contacts -/

namespace Endpoint.PaletteFloor.Inbound

noncomputable def scalarCost (c : ℕ) (L : ℝ) : ℝ :=
  164 + 128 * (4 * (c : ℝ) + 38) + 4 * Real.exp 6 + 2 * L

variable {c : ℕ} {q R B H D C K κ L W F : ℝ}

private theorem weighted_cost (hL : 0 ≤ L) (hK : 100 ≤ K) (hκ : 0 < κ)
    (hC : scalarCost c L ≤ C) :
    32 * (1 + largeJ κ c K) + 4 * Real.exp 6 + 100 + L * (1 + K) * 2 ≤
      C * (1 + K + 1 / (K * κ)) := by
  have hk : 0 ≤ K := by linarith
  have hi : 0 ≤ (K * κ)⁻¹ := by positivity
  have h₁ : 164 + 4 * Real.exp 6 + 2 * L ≤ C := by
    unfold scalarCost at hC
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have h₂ : 2 * L ≤ C := by linarith [Real.exp_pos 6]
  have h₃ : 128 * (4 * (c : ℝ) + 38) ≤ C := by
    unfold scalarCost at hC
    linarith [Real.exp_pos 6]
  simp only [largeJ, div_eq_mul_inv]
  linear_combination h₁ + K * h₂ + (K * κ)⁻¹ * h₃

private theorem energy_cost (hq : 1 ≤ q) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hC : scalarCost c L ≤ C) (henergy : D ≤ 2 * q * B) :
    6 * q * B + 24 * (q * D) + 16 * D + L * (2 * q ^ 2 * B) ≤ C * q ^ 2 * B := by
  have hq' : 0 ≤ q := by linarith
  have he : 86 + 2 * L ≤ C := by
    unfold scalarCost at hC
    linarith [Nat.cast_nonneg (α := ℝ) c, Real.exp_pos 6]
  linear_combination 16 * D * hq + 40 * q * henergy + 6 * q * B * hq + q ^ 2 * B * he

/-- Divide by the common palette factor after charging the two redraw
energies to the block variances. The discard and quarter terms stay fixed. -/
theorem combine (hq : 1 ≤ q) (hR : 0 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hK : 100 ≤ K) (hκ : 0 < κ) (hC : scalarCost c L ≤ C) (henergy : D ≤ 2 * q * B)
    (hmass : F ≤ q * (8 / 1000 * W + 6 * q * B) + q * (H / 4) +
      ((32 * (1 + largeJ κ c K) + 4 * Real.exp 6) * (q * R) + 24 * q * (q * D)) +
      100 * (q * R) + L * (1 + K) * (2 * (q * R)) + 16 * (q * D) +
      L * q * (2 * q ^ 2 * B)) :
    F / q ≤ 8 / 1000 * W + H / 4 + C * (1 + K + 1 / (K * κ)) * R + C * q ^ 2 * B := by
  have hq' : 0 < q := by linarith
  apply (div_le_iff₀ hq').mpr
  linear_combination hmass + q * R * weighted_cost hL hK hκ hC +
    q * energy_cost hq hB hD hC henergy

end Endpoint.PaletteFloor.Inbound
