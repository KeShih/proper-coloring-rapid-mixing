import Endpoint.PaletteFloorMean
import Endpoint.PaletteFloorCover

/-! # Boundary estimates for a single coloring law

The scalar absorption uses nine real numbers. Here every number is computed
from the same graph, palette, partition and test. The two estimates at
singleton parents, the estimate on incoming edges, and the redraw estimate
are the local inputs.
-/

open Finset ColoringFiveQuarters Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def graphTotals (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (Y : I → Finset V)
    (S S₁ S₂ : Finset V) (κ b χ : ℝ) (f : (V → ℕ) → ℝ) : Totals :=
  let r := 10 * b * χ * q
  { P := meanSquare G q f (singletonWeight G (range q) Y S₁ r)
    Γ := meanSquare G q f (islandWeight G (range q) Y S₁ κ r)
    R := meanSquare G q f (weightedCount G q Y S₁ κ r)
    Φ := paletteMoment G q S f (b * χ * q)
    Φ₂ := paletteMoment G q S₂ f r
    incoming := meanSquare G q f (fun x =>
      ∑ i, ∑ l ∈ Y i, incomingMass G (range q) Y S₁ κ r x i l)
    low := meanSquare G q f (lowReturn G q Y S S₁ κ b χ)
    redraw := meanSquare G q f (redrawReturn G q Y S S₁ κ b χ)
    high := meanSquare G q f (highTotal r G q Y S₁ κ b χ) }

structure ContactBounds (C K κ χ q N D Dbl : ℝ) (x : Totals) : Prop where
  attach : x.Φ₂ ≤ C * (N + q ^ 2 * Dbl)
  paths : χ * x.Φ ≤ C * (x.P + x.Φ₂ + D + N)
  incoming : x.incoming ≤ 8 / 1000 * (x.P + x.Γ) + x.Γ / 4 +
    C * (1 + K + 1 / (K * κ)) * x.R + C * q ^ 2 * Dbl
  redraw : x.redraw ≤ C * x.R + C * D

variable {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Y : I → Finset V} {S S₀ S₁ S₂ : Finset V} {κ η b χ M C K : ℝ}
    {d : ℕ} {f : (V → ℕ) → ℝ}

structure BoundaryData (P : BlockPartition G q) (Y : I → Finset V)
    (S S₀ S₁ S₂ : Finset V) (η χ M : ℝ) (d : ℕ) : Prop where
  blocks : ∃ e : I ↪ Fin P.blocks, ∀ i, Y i = P.part (e i)
  islands : ∀ i, Near G (range q) (Y i) d
  row : ∀ i, ∀ l ∈ Y i, ((G.neighborFinset l \ Y i).card : ℝ) ≤ η * q
  edge : ∀ i, (boundary G (Y i) : ℝ) ≤ M * χ * q ^ 2
  outside : S = (univ.biUnion Y)ᶜ
  cover : S ⊆ S₀ ∪ S₁ ∪ S₂
  sub₀ : S₀ ⊆ S
  sub₁ : S₁ ⊆ S
  few : ∀ s ∈ S₀, ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ) ≤ χ * q / 100
  many : ∀ s ∈ S₁, χ * q ≤ 100 * ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ)

theorem graph_estimates {P : BlockPartition G q}
    (h : BoundaryData P Y S S₀ S₁ S₂ η χ M d)
    (hq : 0 < q) (hdeg : ∀ v, G.degree v ≤ q)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hχ : 0 < χ) (hM : 0 ≤ M)
    (hκ : 0 < κ) (hη : 0 ≤ η) (hc : 244 * κ * η ≤ 1/2)
    (hC : highConstant M ≤ C) (hf : finNormSq (Ω G (unifList q)) f = 1)
    (hlocal : ContactBounds C K κ χ q (Fintype.card V * Real.exp (-(b * χ * q)))
      (finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) (blockError P f)
      (graphTotals G q Y S S₁ S₂ κ b χ f)) :
    Estimates C η b K κ χ q (Fintype.card V * Real.exp (-(b * χ * q)))
      (finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) (blockError P f)
      (graphTotals G q Y S S₁ S₂ κ b χ f) := by
  obtain ⟨e, he⟩ := h.blocks
  have hY : Pairwise fun i j => Disjoint (Y i) (Y j) := by
    intro i j hij
    rw [he, he]
    exact P.disjoint _ _ (e.injective.ne hij)
  have hS (i) : Disjoint S₁ (Y i) := by
    refine disjoint_left.mpr fun v hv hi => ?_
    have hs := h.sub₁ hv
    rw [h.outside] at hs
    exact (mem_compl.mp hs) (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  have ha : IsAggregator (aggregate G Y S₁ (range q).card κ) (244 * κ * η) := by
    rw [card_range]
    exact aggregate_isAggregator G Y S₁ (by exact_mod_cast hq) hκ hη hc hY hS h.row
  let r := 10 * b * χ * q
  have hR : 0 ≤ meanSquare G q f (weightedCount G q Y S₁ κ r) :=
    finE_nonneg _ fun x _ => mul_nonneg (sq_nonneg _) (weightedCount_nonneg ha r x)
  have hC' : 0 ≤ C := le_trans (by unfold highConstant; positivity) hC
  refine ⟨?_, ?_, hlocal.attach, hlocal.paths, ?_, ?_, hlocal.incoming, ?_,
    hlocal.redraw, ?_⟩
  · apply finE_nonneg
    intro x _
    apply mul_nonneg (sq_nonneg _)
    exact sum_nonneg fun s _ => div_nonneg
      (mul_nonneg (attenuate_pos _).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · apply finE_nonneg
    intro x _
    apply mul_nonneg (sq_nonneg _)
    exact sum_nonneg fun i _ => mul_nonneg
      (width_nonneg G Y (by simp [hq]) i) (ha.value_nonneg _ _ _)
  · have h₁ := weighted_normalized ha hq hκ hb hχ hY h.many hf
    dsimp only at h₁
    rw [edge_mean] at h₁
    exact h₁
  · have h₂ := return_cover_test (b := b) (χ := χ) ha h.outside h.sub₁ hY f
    rw [edge_mean] at h₂
    exact h₂
  · simp only [graphTotals, paletteMoment_eq]
    exact lowReturn_test h.cover h.sub₀ h.few hY hS hq hdeg hb hχ hκ hη hc h.row f
  · have h₃ := high_normalized r P e he hq hκ ha hY h.islands hb hb₁ hχ.le hM h.edge hC f
    rw [edge_mean] at h₃
    exact h₃.trans (add_le_add (le_add_of_nonneg_right (mul_nonneg hC' hR)) le_rfl)

end
end Endpoint.PaletteFloor
