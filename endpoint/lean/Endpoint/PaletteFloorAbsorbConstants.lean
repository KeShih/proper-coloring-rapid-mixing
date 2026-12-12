import ColoringFiveQuarters.Defs

/-! # Constants in the absorption of the island edge terms

The choice of the threshold precedes the link deficit. All constants in
the input estimates may be bounded by a common positive number `C`.
-/

namespace Endpoint.PaletteFloor

noncomputable section

def response (C K κ : ℝ) : ℝ := C * (3 + K + 1 / (K * κ))

/-- Coefficient of the total boundary weight after the four edge estimates. -/
def feedback (C η b K κ : ℝ) : ℝ :=
  8 / 1000 + 1 / 4 + 244 * κ * η * (C / 100 + 1) + C * (κ / b) +
    response C K κ * (200 * (10 * b) + 8 * κ)

private def slope (C η t : ℝ) : ℝ :=
  244 * η * (C / 100 + 1) + C * (3 + t ^ 2) * (200 * t + 8)

private theorem feedback_eq {C η κ t : ℝ} (ht : 0 < t) (hk : 0 < κ) :
    feedback C η (t * κ / 10) (t ^ 2) κ =
      8 / 1000 + 1 / 4 + slope C η t * κ + C * (210 * t + 8) / t ^ 2 := by
  unfold feedback slope response
  field_simp
  ring

/-- `B₀` and `κ₀` may be arbitrarily small upper bounds imposed by the
attachment, path, and fixed point estimates. -/
theorem absorption_parameters {C η B₀ κ₀ : ℝ} (hC : 0 < C) (hη : 0 ≤ η)
    (hB : 0 < B₀) (hk : 0 < κ₀) :
    ∃ b K κ : ℝ, 0 < b ∧ 10 * b ≤ B₀ ∧ 100 ≤ K ∧ 0 < κ ∧ κ ≤ κ₀ ∧
      feedback C η b K κ ≤ 1 / 2 := by
  let t := max 10 (2180 * C)
  have ht : 10 ≤ t := le_max_left _ _
  have htC : 2180 * C ≤ t := le_max_right _ _
  have htp : 0 < t := by linarith
  have hs : 0 < slope C η t := by unfold slope; positivity
  let κ := min κ₀ (min (B₀ / t) ((1 / 10) / slope C η t))
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₀ : κ ≤ κ₀ := min_le_left _ _
  have hκB : κ ≤ B₀ / t := (min_le_right _ _).trans (min_le_left _ _)
  have hκs : κ ≤ (1 / 10) / slope C η t := (min_le_right _ _).trans (min_le_right _ _)
  have hslow := (le_div_iff₀ hs).mp hκs
  have ht2 : 100 ≤ t ^ 2 := by nlinarith
  have hfast : C * (210 * t + 8) / t ^ 2 ≤ 1 / 10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hu : 210 * t + 8 ≤ 218 * t := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hu hC.le,
      mul_le_mul_of_nonneg_right htC htp.le]
  refine ⟨t * κ / 10, t ^ 2, κ, by positivity, ?_, ht2, hκ, hκ₀, ?_⟩
  · linarith only [(le_div_iff₀ htp).mp hκB]
  rw [feedback_eq htp hκ]
  linarith only [hslow, hfast]

end

end Endpoint.PaletteFloor
