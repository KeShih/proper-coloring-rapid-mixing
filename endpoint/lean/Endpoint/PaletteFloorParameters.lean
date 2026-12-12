import Endpoint.PaletteFloorPaths

/-! # Absolute choices for the palette threshold -/

open Finset ColoringFiveQuarters Endpoint.External
open scoped Classical
namespace Endpoint.PaletteFloor

noncomputable section

universe u

structure Parameters (C η M b K κ : ℝ) : Prop where
  base : 1318 ≤ C
  high : highConstant M ≤ C
  tilt : 0 ≤ η
  edge : 0 ≤ M
  threshold : 0 < b
  small : 2800 * b ≤ 1
  cutoff : 100 ≤ K
  weight : 0 < κ
  contraction : 244 * κ * η ≤ 1 / 2
  absorb : feedback C η b K κ ≤ 1 / 2

/-- The external tolerances for large attachments and heavy colors can
be made arbitrarily small before the link deficit is specified. -/
theorem choose_parameters {C η M B₀ κ₀ : ℝ} (hC : 1318 ≤ C) (hM : highConstant M ≤ C)
    (hη : 0 ≤ η) (hm : 0 ≤ M) (hB : 0 < B₀) (hk : 0 < κ₀) :
    ∃ b K κ, 10 * b ≤ B₀ ∧ κ ≤ κ₀ ∧ Parameters C η M b K κ := by
  have hC' : 0 < C := by linarith
  have hx : 0 < (1 : ℝ) / (488 * (1 + η)) := by positivity
  obtain ⟨b,K,κ,hb,hb₀,hK,hκ,hκ₀,hsmall⟩ :=
    absorption_parameters hC' hη (lt_min hB (by norm_num : (0 : ℝ) < 1/280))
      (lt_min hk hx)
  obtain ⟨hb₀,hb₁⟩ := le_min_iff.mp hb₀
  obtain ⟨hk₀,hk₁⟩ := le_min_iff.mp hκ₀
  refine ⟨b,K,κ,hb₀,hk₀,hC,hM,hη,hm,hb,by linarith,hK,hκ,?_,hsmall⟩
  have hu := (le_div_iff₀ (by positivity : (0:ℝ) < 488 * (1 + η))).mp hk₁
  linarith

def floorFactor (C η K κ : ℝ) : ℝ :=
  C * (2 * errorFactor C η K κ + C + 1) * (1 + blockC.{u})

variable {C η M b K κ χ : ℝ}

theorem Parameters.factor_pos (h : Parameters C η M b K κ) : 0 < floorFactor.{u} C η K κ := by
  have hC : 0 < C := by linarith [h.base]
  have hK : 0 < K := by linarith [h.cutoff]
  have := h.tilt
  have := h.weight
  have := blockC_pos.{u}
  unfold floorFactor errorFactor response
  positivity

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {S : Finset V} {f : (V → ℕ) → ℝ}

theorem Parameters.floor (h : Parameters C η M b K κ)
    (hq : 0 < q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (hχ : 0 < χ)
    (P : BlockPartition G q) (x : Totals) (hx : x.Φ = paletteMoment G q S f (b * χ * q))
    (hh : Estimates C η b K κ χ q (Fintype.card V * Real.exp (-(b * χ * q)))
      (finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) (blockError P f) x) :
    lowPaletteMass G q S f (b * χ * q) ≤
      floorFactor.{u} C η K κ / χ * (Fintype.card V * Real.exp (-(b * χ * q)) +
        (q : ℝ) ^ 82 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) := by
  have hC : 0 < C := by linarith [h.base]
  have hK : 0 < K := by linarith [h.cutoff]
  have hk := h.weight
  have hη := h.tilt
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD : 0 ≤ finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  apply (lowPaletteMass_le S f _).trans
  rw [← hx, div_mul_eq_mul_div, le_div_iff₀ hχ, mul_comm x.Φ, floorFactor,
    mul_assoc (C * (2 * errorFactor C η K κ + C + 1))]
  have hh' := hh.absorb hC hη hK hk (by positivity) (blockError_nonneg P f) hD hq' h.absorb
  exact hh'.trans (mul_le_mul_of_nonneg_left (error_to_single blockC_pos.{u}.le
    (by positivity) hD hq' (blockError_bound P hdeg f))
    (by unfold errorFactor response; positivity))

end
end Endpoint.PaletteFloor
