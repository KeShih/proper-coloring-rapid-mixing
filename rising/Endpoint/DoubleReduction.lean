import Endpoint.TwoLeaf
import Endpoint.SectorInduct
import Endpoint.IslandApplication

/-! # The last vertex type in the simple-graph sector induction -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint

universe u
open Palette

/-- Only a full-list center with two distinct neighbors remains. The
induction hypothesis applies to any smaller live set in the same universe. -/
def DoubleEnergy : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ),
    T.card = 3 → (sector G L s σ T e).Nonempty → SmallerSectors.{u} s.card →
    ∀ v i j, e v = none → i ≠ j → sectorNeighbors G s e v = {i,j} →
      residual G L s σ v ∩ T = T → EnergyAt G L s σ T e v

theorem DoubleEnergy.remaining (h : DoubleEnergy.{u}) : RemainingEnergy.{u} := by
  intro V _ _ G _ L s σ T e hT hne ih v hv _ hc
  rcases hc with ⟨i, hn, hl⟩ | ⟨i, j, hij, hn, hl⟩
  · exact TwoLeaf.energyAt hT hne ih hv hn hl
  · exact h V G L s σ T e hT hne ih v i j hv hij hn hl

/-- The graph-specific energy comparison for any spare-two lists. -/
theorem DoubleEnergy.tree (h : DoubleEnergy.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) : TreeBound G L :=
  h.remaining.listTreeBound G L hL

/-- Conditional on the two-neighbor calculation and the local estimates. -/
theorem endpoint_of_double_energy_and_local (h : DoubleEnergy.{u})
    (hl : LocalEstimates.{u}) : Statement.{u} :=
  endpoint_of_remaining_energy_and_local h.remaining hl

end Endpoint
