import Endpoint.SectorSum
import Endpoint.SectorStep
import Endpoint.Disjoint
import Endpoint.SpareLimit
import Endpoint.Concrete

/-! # From the three-color deletion comparison to the endpoint -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint

universe u

open Palette

/-- Only the three-color deletion comparison is used in this reduction.
The exterior records the fixed colors and the sites using the triple. -/
def TripleDeletion : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
    (∀ v, G.degree v + 2 ≤ q) →
    ∀ (s : Finset V) (σ : V → ℕ), σ ∈ Ω G (unifList q) →
    ∀ T ∈ (range (max q 3)).powersetCard 3,
    ∀ e, SectorStep G (unifList q) s σ T e

theorem Palette.curvature_of_sectors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (Q : Finset ℕ)
    (hQ : 3 ≤ Q.card) (hL : ∀ i, L i ⊆ Q) (hpos : ∀ i ∈ s, 0 < spare G L s σ i)
    (h : ∀ T ∈ Q.powersetCard 3, ∀ e, SectorStep G L s σ T e) :
    SpareCurvature (Walsh.rows (B G L s σ)) (Walsh.weight (B G L s σ)) := by
  refine spare_limit G L s σ hpos ?_
  intro w hw hg c hc f
  refine weighted_bound G L s σ w c f hQ hL hc ?_ ?_
  · exact fun T hT e => sectorBound_of_step G L s σ T e (h T hT e) w hw hg
  · exact fun _ _ _ _ hd => disjoint_mass G L s σ w f hd hw

theorem TripleDeletion.canonical (h : TripleDeletion.{u}) : CanonicalCurvature.{u} := by
  intro V _ _ _ G _ q hL s σ hσ
  refine curvature_of_sectors G (unifList q) s σ (range (max q 3)) ?_ ?_ ?_
    (h V G q hL s σ hσ)
  · simpa only [card_range] using le_max_right q 3
  · exact fun _ => range_mono (le_max_left q 3)
  · have hl : ∀ i, G.degree i + 2 ≤ (unifList q i).card := by simpa [unifList]
    exact fun i _ => lt_of_lt_of_le (by norm_num) (two_le_spare hl s σ i)

/-- The deletion comparison and the local estimates are hypotheses. -/
theorem endpoint_of_deletion_and_local (hd : TripleDeletion.{u})
    (hl : LocalEstimates.{u}) : Statement.{u} :=
  endpoint_of_curvature_and_local hd.canonical hl

end Endpoint
