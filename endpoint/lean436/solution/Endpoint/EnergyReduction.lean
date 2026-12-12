import Endpoint.DeletionEnergy
import Endpoint.Leaf

/-! # The remaining three-color energy inequality -/

open Finset ColoringFiveQuarters Endpoint.Pinning
namespace Endpoint

universe u
open Palette

theorem Palette.full_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ) :
    FullLeaf G L s σ T e := by
  intro v hv hsub hn w hw d hd u x y h
  have ha : Leaf.Thin G s e v := by
    simpa only [Leaf.Thin, filter_filter, sectorNeighbors] using hn
  exact Leaf.constant hv hsub ha w hw d hd u h

def TripleEnergy : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
    (∀ v, G.degree v + 2 ≤ q) →
    ∀ (s : Finset V) (σ : V → ℕ), σ ∈ Ω G (unifList q) →
    ∀ T ∈ (range (max q 3)).powersetCard 3,
    ∀ e, DeletionEnergy G (unifList q) s σ T e

theorem TripleEnergy.deletion (h : TripleEnergy.{u}) : TripleDeletion.{u} := by
  intro V _ _ _ G _ q hL s σ hσ T hT e
  exact step_of_energy G (unifList q) s σ T e (mem_powersetCard.mp hT).2
    (full_leaf G (unifList q) s σ T e) (h V G q hL s σ hσ T hT e)

theorem endpoint_of_energy_and_local (he : TripleEnergy.{u})
    (hl : LocalEstimates.{u}) : Statement.{u} :=
  endpoint_of_deletion_and_local he.deletion hl

end Endpoint
