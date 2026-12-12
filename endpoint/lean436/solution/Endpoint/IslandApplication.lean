import Endpoint.SectorInduct
import Endpoint.External.Island

/-! # Applying the single-island estimate with the hereditary tree bound -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Palette

universe u

theorem RemainingEnergy.listTreeBound (h : RemainingEnergy.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) : TreeBound G L := by
  let Q := (univ.biUnion L) ∪ range 3
  have hQ : 3 ≤ Q.card := by
    simpa only [card_range] using card_le_card (show range 3 ⊆ Q from subset_union_right)
  have hsub : ∀ i, L i ⊆ Q := fun i _ hi =>
    mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  apply treeBound_of_walshCurvature hL
  apply Walsh.walshCurvature_of_cubes
  intro s σ _
  refine ⟨B G L s σ, spare_limit G L s σ ?_ ?_⟩
  · exact fun i _ => lt_of_lt_of_le (by norm_num) (two_le_spare hL s σ i)
  · intro w hw hg c hc f
    refine weighted_bound G L s σ w c f hQ hsub hc ?_ ?_
    · exact fun T hT e => h.weighted G L s σ T e (mem_powersetCard.mp hT).2 w hw hg
    · exact fun _ _ _ _ hd => disjoint_mass G L s σ w f hd hw

/-- The constant is fixed before the graph, the lists, and the palette.
The three-color deletion cases are still required. -/
theorem RemainingEnergy.island (h : RemainingEnergy.{u}) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (L : V → Finset ℕ),
        (∀ v, L v ⊆ range q) → (∀ v, G.degree v + 2 ≤ (L v).card) →
        999 * q ≤ 1000 * Fintype.card V → 1000 * Fintype.card V ≤ 1001 * q →
        (∀ v, 1000 * (Fintype.card V - 1 - G.degree v) ≤ q) →
        HasUnitRateGap G L (c / (q : ℝ) ^ 80) := by
  obtain ⟨c, hc, hgap⟩ := External.island_gap.{u}
  refine ⟨c, hc, ?_⟩
  intro V _ _ _ G _ q L hsub hL hlo hhi hden
  exact hgap G q L hsub hL hlo hhi hden (h.listTreeBound G L hL)

end Endpoint.Palette
