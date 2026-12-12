import Endpoint.PaletteFloorAbsorbConstants

/-! # Absorbing the directed boundary estimates

Each entry in `Totals` denotes an average against the squared test under
the original coloring law. The scalar calculation keeps the relative
coefficients of the incoming and low-palette estimates explicit.
-/

namespace Endpoint.PaletteFloor

noncomputable section

structure Totals where
  P : ℝ
  Γ : ℝ
  R : ℝ
  Φ : ℝ
  Φ₂ : ℝ
  incoming : ℝ
  low : ℝ
  redraw : ℝ
  high : ℝ

/-- The input inequalities in the common normalization of §7. -/
structure Estimates (C η b K κ χ q N D Dbl : ℝ) (x : Totals) : Prop where
  P_nonneg : 0 ≤ x.P
  Γ_nonneg : 0 ≤ x.Γ
  attach : x.Φ₂ ≤ C * (N + q ^ 2 * Dbl)
  paths : χ * x.Φ ≤ C * (x.P + x.Φ₂ + D + N)
  weighted : x.R ≤ (200 * (10 * b) + 8 * κ) * (x.P + x.Γ) + N
  cover : x.P + x.Γ ≤ x.incoming + x.low + x.redraw + x.high
  incoming : x.incoming ≤ 8 / 1000 * (x.P + x.Γ) + x.Γ / 4 +
    C * (1 + K + 1 / (K * κ)) * x.R + C * q ^ 2 * Dbl
  low : x.low ≤ 244 * κ * η * (χ / 100 * x.Φ + x.P + x.Φ₂)
  redraw : x.redraw ≤ C * x.R + C * D
  high : x.high ≤ C * (κ / b) * (x.P + x.Γ) + C * x.R + C * q * Dbl

def errorFactor (C η K κ : ℝ) : ℝ :=
  3 * C + 244 * κ * η * (C * (C + 1) / 100 + C) + response C K κ

variable {C η b K κ χ q N D Dbl : ℝ} {x : Totals}

private theorem Estimates.path_bound (h : Estimates C η b K κ χ q N D Dbl x)
    (hC : 0 < C) (hbl : 0 ≤ Dbl)
    (hD : 0 ≤ D) :
    χ * x.Φ ≤ C * (x.P + x.Γ + (C + 1) * (N + D + q ^ 2 * Dbl)) := by
  apply h.paths.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [h.Γ_nonneg, h.attach, mul_nonneg hC.le hD, mul_nonneg (sq_nonneg q) hbl]

/-- The only appearance of `1 / (K * κ)` is multiplied by the full
coefficient `200 B + 8 κ` of the weighted palette sum. -/
theorem Estimates.feedback_bound (h : Estimates C η b K κ χ q N D Dbl x)
    (hC : 0 < C) (hη : 0 ≤ η) (hK : 0 < K) (hκ : 0 < κ) (hN : 0 ≤ N)
    (hbl : 0 ≤ Dbl) (hD : 0 ≤ D) (hq : 1 ≤ q) :
    x.P + x.Γ ≤ feedback C η b K κ * (x.P + x.Γ) +
      errorFactor C η K κ * (N + D + q ^ 2 * Dbl) := by
  let E := N + D + q ^ 2 * Dbl
  let W := x.P + x.Γ
  have hq₂ : q * Dbl ≤ q ^ 2 * Dbl := mul_le_mul_of_nonneg_right (by nlinarith) hbl
  have hqE : q * Dbl ≤ E := hq₂.trans (le_add_of_nonneg_left (add_nonneg hN hD))
  have hDE : D ≤ E := (le_add_of_nonneg_left hN).trans (le_add_of_nonneg_right (by positivity))
  have hNE : N ≤ E := (le_add_of_nonneg_right hD).trans (le_add_of_nonneg_right (by positivity))
  have hpath := h.path_bound hC hbl hD
  have hl : x.low ≤ 244 * κ * η *
      ((C / 100 + 1) * W + (C * (C + 1) / 100 + C) * E) := by
    apply h.low.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold W E
    linarith only [hpath, h.attach, h.Γ_nonneg, mul_nonneg hC.le hD]
  have ht : W ≤ (8 / 1000 + 1 / 4 + C * (κ / b)) * W + x.low +
      response C K κ * x.R + 3 * C * E := by
    have hq2E : q ^ 2 * Dbl ≤ E := le_add_of_nonneg_left (add_nonneg hN hD)
    unfold W response
    linear_combination h.cover + h.incoming + h.redraw + h.high +
      1/4 * h.P_nonneg + C * hq2E + C * hqE + C * hDE
  have hr : 0 ≤ response C K κ := by unfold response; positivity
  have hw : x.R ≤ (200 * (10 * b) + 8 * κ) * W + E :=
    h.weighted.trans (add_le_add_right hNE _)
  change W ≤ feedback C η b K κ * W + errorFactor C η K κ * E
  unfold feedback errorFactor
  linear_combination ht + hl + response C K κ * hw

/-- After absorption, only the exponentially small error and the block
energy remain. The threshold constant is unchanged. -/
theorem Estimates.absorb (h : Estimates C η b K κ χ q N D Dbl x)
    (hC : 0 < C) (hη : 0 ≤ η) (hK : 0 < K) (hκ : 0 < κ) (hN : 0 ≤ N)
    (hbl : 0 ≤ Dbl) (hD : 0 ≤ D) (hq : 1 ≤ q)
    (hsmall : feedback C η b K κ ≤ 1 / 2) :
    χ * x.Φ ≤ C * (2 * errorFactor C η K κ + C + 1) * (N + D + q ^ 2 * Dbl) := by
  have ht := h.feedback_bound hC hη hK hκ hN hbl hD hq
  have hle := mul_le_mul_of_nonneg_right hsmall (add_nonneg h.P_nonneg h.Γ_nonneg)
  have hw : x.P + x.Γ ≤ 2 * errorFactor C η K κ * (N + D + q ^ 2 * Dbl) := by
    linarith only [ht, hle]
  linear_combination h.path_bound hC hbl hD + C * hw

/-- The exponent 82 is the sum of the two powers paid for the contact
changes and the power 80 of the block comparison. -/
theorem error_to_single {M : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hq : 1 ≤ q) (hblock : Dbl ≤ M * q ^ 80 * D) :
    N + D + q ^ 2 * Dbl ≤ (1 + M) * (N + q ^ 82 * D) := by
  have hp : (1 : ℝ) ≤ q ^ 82 := one_le_pow₀ hq
  have hs : D ≤ q ^ 82 * D := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hD
  linear_combination hs + q ^ 2 * hblock + mul_nonneg hM hN

/-- An absolute threshold and a uniform numerator for the floor estimate.
The graph, its link deficit and all test-dependent data are quantified last. -/
theorem floor_constants {M B₀ κ₀ : ℝ} (hC : 0 < C) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hB : 0 < B₀) (hk : 0 < κ₀) :
    ∃ b K κ A : ℝ, 0 < b ∧ 10 * b ≤ B₀ ∧ 100 ≤ K ∧ 0 < κ ∧ κ ≤ κ₀ ∧ 0 < A ∧
      ∀ χ q N D Dbl : ℝ, ∀ x : Totals, 0 < χ → 1 ≤ q → 0 ≤ N → 0 ≤ D → 0 ≤ Dbl →
        Dbl ≤ M * q ^ 80 * D → Estimates C η b K κ χ q N D Dbl x →
        x.Φ ≤ A / χ * (N + q ^ 82 * D) := by
  obtain ⟨b, K, κ, hb, hu, hK, hκ, hκ₀, hsmall⟩ := absorption_parameters hC hη hB hk
  have hK' : 0 < K := by linarith
  let L := C * (2 * errorFactor C η K κ + C + 1)
  have hL : 0 < L := by unfold L errorFactor response; positivity
  refine ⟨b, K, κ, L * (1 + M), hb, hu, hK, hκ, hκ₀, by positivity, ?_⟩
  intro χ q N D Dbl x hχ hq hN hD hbl hblock h
  rw [div_mul_eq_mul_div, le_div_iff₀ hχ, mul_comm x.Φ, mul_assoc L]
  exact (h.absorb hC hη hK' hκ hN hbl hD hq hsmall).trans
    (mul_le_mul_of_nonneg_left (error_to_single hM hN hD hq hblock) hL.le)

end

end Endpoint.PaletteFloor
