import Endpoint.PaletteFloorIncomingBadTransfer
import Endpoint.PaletteFloorIncomingBadClass

/-! # The total cost of excluded row events in the original coloring law -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.Release Endpoint.External
namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q d c c₂ : ℕ}
    {Y : I → Finset V} {S : Finset V} {κ u : ℝ}
    (r : ℝ) (ha : IsAggregator (aggregate G Y S (range q).card κ) u)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hS : ∀ i, Disjoint S (Y i)) (hq : 0 < q) (hdeg : ∀ v, G.degree v ≤ q)
    (hd : ∀ i, Near G (range q) (Y i) d)
    (hscale : 384000 * Real.exp 9 * d ≤ (q : ℝ)) (hc : 68000 * Real.exp 9 ≤ (c : ℝ))
    (hlarge : 2 * c ≤ q) (hc₂ : 20000000 * Real.exp 9 ≤ (c₂ : ℝ))

local notation "P" => (range q)
local notation "m" => (incomingMass G P Y S κ r)

include ha hY hS hq hdeg hd hscale hc hlarge hc₂

theorem discard_test (i : I) (l : Y i) (f : (V → ℕ) → ℝ) :
    meanSquare G q f (fun x => if discard G P (Y i) c c₂ l x then m x i l.val else 0) ≤
      8 / 1000 * meanSquare G q f (fun x => m x i l.val) + 3 * blockVar G P (Y i) f := by
  have hq' : 0 < (range q).card := by simpa
  have hdeg' : ∀ v, G.degree v ≤ (range q).card := by simpa
  apply discard_transfer r ha hY hS hq hdeg hd hscale hc hlarge
  intro s _
  have hscale' : 768 * Real.exp 9 * d ≤ ((range q).card : ℝ) := by
    rw [card_range]
    linarith only [hscale, show 0 ≤ Real.exp 9 * d by positivity]
  exact (exterior_dense G P (Y i) (hd i) s).class_tail
    (incoming_row_tilt r ha hY hq' hdeg' i l.val s)
    (Real.one_le_exp_iff.mpr (by norm_num))
    (fun _ _ => (incoming_row_bounds r ha hY hS hq' hdeg' _ i l.val).1)
    hscale' hc₂ l

/-- All three exceptions together cost at most 8/1000 of the edge weight
plus six times the palette size times the total block variance. -/
theorem discard_sum (B : BlockPartition G q) (e : I ↪ Fin B.blocks)
    (he : ∀ i, Y i = B.part (e i)) (f : (V → ℕ) → ℝ) :
    meanSquare G q f (fun x => ∑ i, ∑ l : Y i,
      if discard G P (Y i) c c₂ l x then m x i l.val else 0) ≤
      8 / 1000 * meanSquare G q f (edgeWeight G P Y S κ r) + 6 * q * blockError B f :=
  sum_row_estimates r ha hY hq hd B e he f
    (fun i l => discard_test r ha hY hS hq hdeg hd hscale hc hlarge hc₂ i l f)

end
end Endpoint.PaletteFloor
