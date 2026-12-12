import Endpoint.PaletteFloorTotals
import Endpoint.PaletteTwoHopPartition
import Endpoint.OrderProjection

/-! # Two-hop paths and the exceptional event for a partition -/

open Finset ColoringFiveQuarters Endpoint.External
open scoped Classical
namespace Endpoint.PaletteFloor

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Y : I → Finset V} {S S₀ S₁ S₂ : Finset V} {κ η b χ M C : ℝ}
    {d : ℕ} {f : (V → ℕ) → ℝ}

theorem attachment_mean (hS : S = (univ.biUnion Y)ᶜ) (r : ℝ) :
    TwoHop.attachment G q S f S₁ r =
      meanSquare G q f (singletonWeight G (range q) Y S₁ r) := by
  simp only [TwoHop.attachment, TwoHop.test, TwoHop.boundaryWeight,
    TwoHop.outside_eq_card G Y hS, meanSquare, singletonWeight]
  rfl

theorem path_bound {P : BlockPartition G q} (h : BoundaryData P Y S S₀ S₁ S₂ η χ M d)
    (hq : 0 < q) (hdeg : ∀ i, G.degree i + 2 ≤ q)
    (hl : ∀ s ∈ S, Geometry.edges G (G.neighborFinset s) (G.neighborFinset s) ≤
      (1 - χ) * (q : ℝ)^2)
    (hr : 1 ≤ b * χ * q) (hb : 2800 * b ≤ 1) (hχ : 0 < χ) (hχ' : χ ≤ 1)
    (hf : finNormSq (Ω G (unifList q)) f = 1) (hC : 1318 ≤ C) :
    let x := graphTotals G q Y S S₁ S₂ κ b χ f
    χ * x.Φ ≤ C * (x.P + x.Φ₂ + finInner (Ω G (unifList q)) f (Lop G (unifList q) f) +
      Fintype.card V * Real.exp (-(b * χ * q))) := by
  have hs : 2800 * (b * χ * q) ≤ χ * q := by
    linear_combination χ * q * hb
  have h₀ (i) (hi : i ∈ S₀) : (TwoHop.outside G S i : ℝ) ≤ χ * q / 100 := by
    rw [TwoHop.outside_eq_card G Y h.outside]
    exact h.few _ hi
  have hpart : S \ S₀ ⊆ S₁ ∪ S₂ := by
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_sdiff.mp hi
    rcases mem_union.mp (h.cover hi) with h₁|h₂
    · exact mem_union_left _ ((mem_union.mp h₁).resolve_left hi')
    · exact mem_union_right _ h₂
  have hh := TwoHop.path_estimate G q S f S₀ S₁ S₂ hdeg hq hr hs hχ.le hχ'
    h₀ hl hpart hf hC
  rw [attachment_mean h.outside, show 10 * (b * χ * q) = 10 * b * χ * q by ring] at hh
  exact hh

def lowEvent (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (S : Finset V)
    (r : ℝ) (x : V → ℕ) : Prop := ∃ i ∈ S, (availCard G (unifList q) x i : ℝ) ≤ r

theorem exception_le (S : Finset V) (f : (V → ℕ) → ℝ) (r : ℝ) :
    finE (Ω G (unifList q)) (Order.exception (lowEvent G q S r) f) ≤
      lowPaletteMass G q S f r := by
  unfold lowPaletteMass
  rw [← finE_sum]
  refine finE_mono _ fun x _ => ?_
  unfold Order.exception
  split
  · rename_i h
    obtain ⟨i, hi, h'⟩ := h
    refine le_trans ?_ (single_le_sum (fun j _ => ?_) hi)
    · rw [if_pos h']
    · split <;> positivity
  · apply sum_nonneg
    intro _ _
    split <;> positivity

end
end Endpoint.PaletteFloor
