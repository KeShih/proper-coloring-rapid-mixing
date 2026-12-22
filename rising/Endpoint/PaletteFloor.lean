import Endpoint.PaletteFloorTwoScales

/-! # Selecting the two scales before testing the coloring -/

open Finset ColoringFiveQuarters Endpoint.Geometry
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section
universe u

variable {a t ζ : ℝ}

def Joint (G : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel G.Adj]
    (m : ℕ) (t a : ℝ) (I : Finset W) : Prop :=
  Partition G m t a I ∧ Partition G m t coarse I ∧
  (∀ v ∈ I, island G m t a v ⊆ island G m t coarse v) ∧
  leftover G m t coarse I ⊆ leftover G m t a I ∧
  weak G m t a I ⊆ leftover G m t coarse I ∧
  ∀ v ∈ I, edges G (island G m t a v) (weak G m t a I) ≤ 5 * t ^ 2 * (m : ℝ) ^ 2

/-- The threshold for the ordered reveal is uniform over all its active
sites. The sharper two-scale result holds on the very same partition. -/
theorem reveal_floor (ha : 0 < a) (ha' : a ≤ coarse) (ht : 0 < t) (hta : t ≤ a/100)
    (hz : ζ ≤ 1/10) :
    ∃ b α : ℝ, 0 < b ∧ 0 < α ∧ 0 < sepScale b ∧
    ∀ r : ℕ, ∃ K J : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (m : ℕ),
      (∀ v, H.degree v + 2 ≤ m) →
      (K : ℝ) * Real.log (Fintype.card W + (1 : ℝ)) ≤ m → m ≤ 2 * Fintype.card W →
      ∃ I : Finset W, Joint H m t a I ∧
      ∀ f : (W → ℕ) → ℝ, finNormSq (Ω H (unifList m)) f = 1 →
      finInner (Ω H (unifList m)) f (Lop H (unifList m) f) ≤
        1 / ((Fintype.card W : ℝ) + 1)^J →
      let S := leftover H m t a I
      let B := lowEvent H m S (α * m)
      finE (Ω H (unifList m)) (Order.exception B f) ≤ 1 / ((Fintype.card W : ℝ) + 1)^r ∧
      varyingMass H m S f (siteThreshold H m I t a b) +
        varyingMass H m (S.filter (fun s => degreeIn H S s < ζ * m)) f
          (fun s => sepScale b * separation H m I t a s) ≤
        1 / ((Fintype.card W : ℝ) + 1)^r := by
  obtain ⟨C,b,K,κ,h⟩ := coefficients_exist
  have hb := h.base.threshold
  refine ⟨b, min (b * t ^ 2) (a / 8000000), hb, by positivity, sepScale_pos hb, ?_⟩
  intro r
  obtain ⟨K₀,J,h₁⟩ := two_scales.{u} h ha ha' ht hta hz r
  refine ⟨K₀,J,?_⟩
  intro W _ _ _ H _ m hdeg hlo hhi
  obtain ⟨w⟩ := ‹Nonempty W›
  have hm : 0 < m := by have := hdeg w; omega
  obtain ⟨I,hP,hP',hsub,hl,hw,he⟩ :=
    nested_islands hdeg hm ht hta ha' (show coarse < 1/10 by linarith [coarse_le])
  refine ⟨I, ⟨hP,hP',hsub,hl,hw,he⟩, ?_⟩
  intro f hf hD S B
  have hs := h₁ W H m hdeg hlo hhi I hP hP' hw f hf hD
  refine ⟨(exception_le _ _ _).trans (uniform_le.trans (le_trans ?_ hs)), hs⟩
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro _ _
  apply finE_nonneg
  intro _ _
  split <;> positivity

end
end Endpoint.PaletteFloor
