import Endpoint.PaletteWeightsMain
import Endpoint.PaletteWeightsGraphBudget

/-! # The two mass estimates for island boundaries -/

open Finset ColoringFiveQuarters
namespace Endpoint.PaletteFloor

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
  (Y : I → Finset V) (S : Finset V) {κ η B χ : ℝ}

/-- The same graph weights satisfy the incoming mass comparison and the
palette-size estimate, with threshold B χ q on the singleton parents. -/
theorem boundary_estimates (hq : 0 < P.card) (hκ : 0 < κ) (hη : 0 ≤ η)
    (hc : 244 * κ * η ≤ 1 / 2) (hB : 0 ≤ B)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hS : ∀ i, Disjoint S (Y i))
    (hrow : ∀ i, ∀ l ∈ Y i, ((G.neighborFinset l \ Y i).card : ℝ) ≤ η * P.card)
    (hcontact : ∀ s ∈ S, χ * P.card ≤ 100 * ((G.neighborFinset s ∩ univ.biUnion Y).card : ℝ))
    (x : V → C) :
    let r := B * χ * P.card
    (∑ i, width G Y P.card i * rho G P Y S κ r x i ≤ 4 * edgeWeight G P Y S κ r x) ∧
    (∑ v, omega G P Y S κ r x v * availCard G (fun _ => P) x v / P.card ≤
      (200 * B + 8 * κ) * edgeWeight G P Y S κ r x + Fintype.card V * Real.exp (-r)) := by
  have h := aggregate_isAggregator G Y S (by exact_mod_cast hq) hκ hη hc hY hS hrow
  exact ⟨total_rho_bound _ h hq hY x, weighted_palette h hq hκ.le hB hY hcontact x⟩

end Endpoint.PaletteFloor
