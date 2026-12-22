import Endpoint.DoubleTransportCore
import Endpoint.InductionReduction
import Endpoint.DoubleReduction

/-! # The sector deletion comparison from the multigraph induction step

The exterior is fixed even after passing to deletion states. Therefore
the same projection fibres occur in the sector and on its reduced graph.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint

universe u

open Palette

namespace Palette

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V} {σ : V → ℕ}
  {T : Finset ℕ} {e : V → Option ℕ}

private theorem projected_iff (x₀ : ↥(sector G L s σ T e)) (c : ℕ) (v : V)
    (x y : ↥(sector G L s σ T e)) :
    let H := sectorGraph G e
    let J := sectorList G L s σ T e c
    let τ : V → ℕ := fun _ => c
    let E := (sectorPinnedEquiv x₀ c).trans (SimpleModes.states H J τ)
    project G L s σ T e v x = project G L s σ T e v y ↔
      (Multi.ofSimple H).project J v (E x) = (Multi.ofSimple H).project J v (E y) := by
  intro H J τ E
  rw [project_eq, Multi.project_eq]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  simp only [E, Equiv.trans_apply, SimpleModes.states_val, sectorPinnedEquiv_apply]
  by_cases hi : e i = none
  · simp [hi]
  · simp [hi, exterior_eq x y hi]

/-- A single application of the multigraph induction step on the sector
graph gives the comparison at any positive-spare live vertex. -/
theorem energyAt_of_induction (h : Multi.InductionStep.{u}) (hT : T.card = 3)
    (x₀ : ↥(sector G L s σ T e)) {v : V} (hv : e v = none)
    (hr : 0 < localSpare G L s σ T e v) : EnergyAt G L s σ T e v := by
  intro w hw hp hu d hd u
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < T.card by omega)
  let H := sectorGraph G e
  let J := sectorList G L s σ T e c
  let τ : V → ℕ := fun _ => c
  let N := Multi.ofSimple H
  let K := (sectorModeEquiv x₀ hc).trans (SimpleModes.modes H J τ)
  let E := (sectorPinnedEquiv x₀ c).trans (SimpleModes.states H J τ)
  have hJ (i : V) : J i ⊆ T := by
    unfold J sectorList
    split
    · exact inter_subset_right
    · exact singleton_subset_iff.mpr hc
  have hsp (i : V) (hi : e i = none) :
      localSpare G L s σ T e i = N.spare J i := by
    rw [localSpare_eq_sector x₀ c hi, Multi.spare, Multi.degree_ofSimple]
  have ht (k : ↥(modes G L s σ T e)) :
      Walsh.trees (B G L s σ) k.val = N.trees J τ (K k) :=
    (sectorModeEquiv_trees x₀ hc k).trans (SimpleModes.trees_eq H J τ _)
  have hd' : Wins (N.trees J τ) (fun D => ∑ i ∈ D, w i) (d ∘ K.symm) := by
    intro l
    obtain ⟨k, rfl⟩ := K.surjective l
    rw [Function.comp_apply, K.symm_apply_apply, ← ht]
    exact hd k
  have hstep := h V N T J τ hT.le hJ (Multi.before_of_induction h _)
    ⟨(E x₀).val, (E x₀).property⟩ v (hr.trans_eq (hsp v hv)) w hw hp hu _ hd'
  rw [← hsp v hv] at hstep
  refine hstep.transport_energy K E ?_ ?_ ?_ (fun j => project_surjective j)
    (N.project_surjective J v) (projected_iff x₀ c v) u
  · intro k x
    exact (sectorModeEquiv_rows x₀ hc k x).trans (SimpleModes.rows_eq H J τ _ _)
  · intro k
    rw [N.weight_eq J τ hd', Function.comp_apply, K.symm_apply_apply]
  · intro k
    rw [Function.comp_apply, K.symm_apply_apply]
    obtain ⟨hpair, he⟩ := mem_modes.mp k.property
    let base : ↥(pinned G L s σ) := ⟨k.val.1.val.1, (Cube.spec k.val.1).1⟩
    let y : ↥(sector G L s σ T e) := ⟨base, mem_sector.mpr he⟩
    exact sum_congr rfl fun i hi => hsp i
      (active_sector_live y hpair (active_mark (hd k).1) hi)

end Palette

/-- A full-list centre with two distinct neighbours has local spare one. -/
theorem Multi.InductionStep.doubleEnergy (h : Multi.InductionStep.{u}) : DoubleEnergy.{u} := by
  intro V _ _ G _ L s σ T e hT hn _ v i j hv hij hne hfull
  obtain ⟨z, hz⟩ := hn
  refine energyAt_of_induction h hT ⟨z, hz⟩ hv ?_
  rw [localSpare_live hv, hne, card_pair hij, hfull, hT]
  norm_num

end Endpoint
