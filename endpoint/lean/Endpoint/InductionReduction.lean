import Endpoint.MultiReduction
import Endpoint.SectorModes

/-! # Three-color multigraph induction suffices for ordinary curvature -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint

universe u

open Palette

theorem Palette.sector_of_induction {V : Type u} [Fintype V] [DecidableEq V]
    (h : Multi.InductionStep.{u}) (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (s : Finset V) (σ : V → ℕ) (T : Finset ℕ)
    (e : V → Option ℕ) (hT : T.card = 3)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w) :
    SectorBound G L s σ T e (localSpare G L s σ T e) w := by
  by_cases hn : (sector G L s σ T e).Nonempty
  · obtain ⟨z, hz⟩ := hn
    let x₀ : ↥(sector G L s σ T e) := ⟨z, hz⟩
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < T.card by omega)
    let H := sectorGraph G e
    let J := sectorList G L s σ T e c
    let τ : V → ℕ := fun _ => c
    have hJ (i : V) : J i ⊆ T := by
      unfold J sectorList
      split
      · exact inter_subset_right
      · exact singleton_subset_iff.mpr hc
    have h' := simple_energy h H T J τ hT.le hJ w hw hg
    change Energy (psi G L s σ T e)
      (fun k => Walsh.trees (B G L s σ) k.val) (localSpare G L s σ T e) w
    refine h'.transport (sectorModeEquiv x₀ hc) (sectorPinnedEquiv x₀ c)
      (sectorModeEquiv_rows x₀ hc) (sectorModeEquiv_trees x₀ hc) ?_
    intro k d hd i hi
    obtain ⟨hp, he⟩ := mem_modes.mp k.property
    let base : ↥(pinned G L s σ) := ⟨k.val.1.val.1, (Cube.spec k.val.1).1⟩
    let y : ↥(sector G L s σ T e) := ⟨base, mem_sector.mpr he⟩
    have he' : e i = none := active_sector_live y hp (active_mark hd) hi
    exact (localSpare_eq_sector x₀ c he').trans (SimpleModes.spare_eq_degree H J τ i).symm
  · have : IsEmpty ↥(sector G L s σ T e) := ⟨fun x => hn ⟨x.val, x.property⟩⟩
    intro d _ f
    simp [cost, slow, coeff]

theorem Multi.InductionStep.canonical (h : Multi.InductionStep.{u}) :
    CanonicalCurvature.{u} := by
  intro V _ _ _ G _ q hq s σ _
  let Q := range (max q 3)
  let L : V → Finset ℕ := unifList q
  have hL (i : V) : L i ⊆ Q := range_mono (le_max_left q 3)
  have hQ : 3 ≤ Q.card := by simp [Q]
  have hl : ∀ i, G.degree i + 2 ≤ (L i).card := by simpa [L, unifList]
  have hp : ∀ i ∈ s, 0 < Pinning.spare G L s σ i :=
    fun i _ => lt_of_lt_of_le (by norm_num) (two_le_spare hl s σ i)
  refine spare_limit G L s σ hp ?_
  intro w hw hg c hc f
  refine weighted_bound G L s σ w c f hQ hL hc ?_ ?_
  · exact fun T hT e => sector_of_induction h G L s σ T e (mem_powersetCard.mp hT).2 w hw hg
  · exact fun _ _ _ _ hd => disjoint_mass G L s σ w f hd hw

theorem endpoint_of_multigraph_step_and_local (h : Multi.InductionStep.{u})
    (hl : LocalEstimates.{u}) : Statement.{u} :=
  endpoint_of_curvature_and_local h.canonical hl

end Endpoint
