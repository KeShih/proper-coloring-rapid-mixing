import Mathlib

/-! Ported verbatim (imports and namespace adapted) from the user-supplied
`potts-lean-kernel-checkpoint.zip` (SHA-256 d321ebc1…ae35b), originally checked with
Lean 4.36.0 and Mathlib fc4f59e5; re-checked here with Lean 4.33.1. -/

/-! Finite normalization and event transfer used by the phase decoder.
The phase tensors and the randomized complexity reduction are not inputs to Lean here. -/
open scoped BigOperators
namespace Potts.Freeze
noncomputable section

theorem normalize_event_domination (Z Z' x y L U : ℝ)
    (hZ : 0 < Z) (hZ' : 0 < Z') (hx : 0 ≤ x) (hU : 0 ≤ U)
    (h₁ : y ≤ U * x) (h₂ : Z ≤ L * Z') :
    y / Z' ≤ (L * U) * (x / Z) := by
  have hratio : Z / Z' ≤ L := (div_le_iff₀ hZ').2 h₂
  calc
    y / Z' ≤ (U * x) / Z' := div_le_div_of_nonneg_right h₁ hZ'.le
    _ = (U * x) * (Z / Z') / Z := by field_simp
    _ ≤ (U * x) * L / Z := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (mul_nonneg hU hx)) hZ.le
    _ = (L * U) * (x / Z) := by ring

theorem finite_event_domination {α : Type*} (S E : Finset α)
    (w v : α → ℝ) (L U : ℝ) (hw : ∀ x ∈ E, 0 ≤ w x) (hU : 0 ≤ U)
    (hZ : 0 < ∑ x ∈ S, w x) (hZ' : 0 < ∑ x ∈ S, v x)
    (h₁ : ∀ x ∈ E, v x ≤ U * w x) (h₂ : (∑ x ∈ S, w x) ≤ L * (∑ x ∈ S, v x)) :
    (∑ x ∈ E, v x) / (∑ x ∈ S, v x) ≤
      (L * U) * ((∑ x ∈ E, w x) / (∑ x ∈ S, w x)) := by
  apply normalize_event_domination _ _ _ _ _ _ hZ hZ' (Finset.sum_nonneg hw) hU _ h₂
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h₁

end
end Potts.Freeze

