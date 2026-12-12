import Endpoint.SectorInductCore
import Endpoint.LeafEnergy

/-! # The two remaining deletion comparisons

An isolated site or a full-list leaf reduces to one smaller sector.
Only two-colour leaves and full-list sites with two distinct neighbours
still require a comparison with the smaller instances.
-/

open Finset ColoringFiveQuarters

namespace Endpoint

universe u

namespace Palette

/-- Use the induction hypothesis on the graph with all incidences at
the deleted site removed and its exterior label fixed. -/
theorem elementaryEnergy : ElementaryEnergy.{u} := by
  intro V _ _ G _ L s σ T e hT _ ih v hv hr hcase w hw hp hu d hd u
  refine LeafEnergy.deletion_step hv hT hr hcase ?_ w hw hp hu d hd u
  intro c _ hc
  exact ih V (G.deleteIncidenceSet v) L (s.erase v) (Function.update σ v c)
    T (Function.update e v (some c)) hc hT

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)

/-- Deletion energy in every three-colour sector. -/
theorem RemainingEnergy.deletionEnergy (h : RemainingEnergy.{u}) (hT : T.card = 3) :
    DeletionEnergy G L s σ T e :=
  energy_of_smaller G L s σ T e elementaryEnergy h hT
    (smallerSectors_of_energy elementaryEnergy h s.card)

/-- Weighted curvature on arbitrary sectors, with no sign restriction on
the local spare vector. -/
theorem RemainingEnergy.weighted (h : RemainingEnergy.{u}) (hT : T.card = 3)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w) :
    SectorBound G L s σ T e (localSpare G L s σ T e) w :=
  smallerSectors_of_energy elementaryEnergy h (s.card + 1) V G L s σ T e
    (Nat.lt_succ_self _) hT w hw hg

theorem RemainingEnergy.tripleEnergy (h : RemainingEnergy.{u}) : TripleEnergy.{u} := by
  intro W _ _ _ F _ q _ d τ _ Q hQ a
  exact h.deletionEnergy F (unifList q) d τ Q a (mem_powersetCard.mp hQ).2

end Palette

theorem endpoint_of_remaining_energy_and_local (h : Palette.RemainingEnergy.{u})
    (hl : LocalEstimates.{u}) : Statement.{u} :=
  endpoint_of_energy_and_local h.tripleEnergy hl

end Endpoint
