import Endpoint.DoubleSpare

/-! # Exhaustive graph cases at a vertex of degree two -/

open Finset

namespace Endpoint.Multi

variable {V C : Type*} [DecidableEq V] (M : Multi V) (v : V)

/-- The two incidences at the deleted vertex have the same endpoint. -/
def ParallelNeighbor (x : {i : V // i ≠ v}) : Prop :=
  ∀ i, M.mult v i = if i = x.val then 2 else 0

variable {M v} {x : {i : V // i ≠ v}}

lemma ParallelNeighbor.adj (hp : M.ParallelNeighbor v x) (i : V) :
    M.support.Adj v i ↔ i = x.val := by
  rw [support_adj, hp i]
  split <;> simp_all

lemma ParallelNeighbor.deg (hp : M.ParallelNeighbor v x) (d : Finset V) :
    M.deg d v = if x.val ∈ d then 2 else 0 := by
  unfold ParallelNeighbor at hp
  simp only [Multi.deg, hp, sum_ite_eq']

variable [Fintype V]

lemma ParallelNeighbor.degree (hp : M.ParallelNeighbor v x) : M.degree v = 2 := by
  simp [Multi.degree, hp.deg]

theorem ParallelNeighbor.spare (hp : M.ParallelNeighbor v x)
    (L : V → Finset C) (d : Finset {i : V // i ≠ v}) :
    ∑ i ∈ includeSet v d, M.spare L i =
      (∑ i ∈ d, (M.delete v).spare (fun j => L j.val) i) - if x ∈ d then 2 else 0 := by
  simp [spare_includeSet, hp.deg]

theorem TwoNeighbors.spare {y : {i : V // i ≠ v}} (hn : M.TwoNeighbors v x y)
    (L : V → Finset C) (d : Finset {i : V // i ≠ v}) :
    ∑ i ∈ includeSet v d, M.spare L i =
      (∑ i ∈ d, (M.delete v).spare (fun j => L j.val) i) -
        ((if x ∈ d then 1 else 0) + (if y ∈ d then 1 else 0)) := by
  simp [spare_includeSet, hn.deg]

/-- Multiplicity is included in the degree, so two incidences either give
one double edge or two distinct single edges. -/
theorem degree_two_cases (hd : M.degree v = 2) :
    (∃ x, M.ParallelNeighbor v x) ∨ ∃ x y, M.TwoNeighbors v x y := by
  have hs : ∑ i, M.mult v i = 2 := hd
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne (by decide : 2 ≠ 0))
  have hiv : i ≠ v := fun e => hi (e.symm ▸ M.loopless v)
  have he := sum_erase_add univ (M.mult v) (mem_univ i)
  rw [hs] at he
  by_cases hz : ∑ j ∈ univ.erase i, M.mult v j = 0
  · left
    refine ⟨⟨i, hiv⟩, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl]
      omega
    · rw [if_neg hj]
      exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j
        (mem_erase.mpr ⟨hj, mem_univ _⟩)
  obtain ⟨j, hj, hpos⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hji := (mem_erase.mp hj).1
  have hjv : j ≠ v := fun e => hpos (e.symm ▸ M.loopless v)
  have he' := sum_erase_add (univ.erase i) (M.mult v) hj
  have hu : ∑ k ∈ (univ.erase i).erase j, M.mult v k = 0 := by omega
  refine Or.inr ⟨⟨i, hiv⟩, ⟨j, hjv⟩, fun e => hji (congrArg Subtype.val e.symm), ?_⟩
  intro k
  change M.mult v k = if k = i ∨ k = j then 1 else 0
  split
  · rename_i hk
    rcases hk with rfl | rfl <;> omega
  · rename_i hk
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hu k
      (mem_erase.mpr ⟨fun e => hk (.inr e), mem_erase.mpr ⟨fun e => hk (.inl e), mem_univ _⟩⟩)

omit [DecidableEq V] in
theorem degree_two_full {L : V → Finset C} {T : Finset C}
    (hT : T.card ≤ 3) (hL : L v ⊆ T) (hd : M.degree v = 2) (hs : 0 < M.spare L v) :
    T.card = 3 ∧ L v = T ∧ M.spare L v = 1 := by
  rw [spare, hd, sub_pos] at hs
  have hc : 2 < (L v).card := by exact_mod_cast hs
  have hl := card_le_card hL
  refine ⟨by omega, eq_of_subset_of_card_le hL (by omega), ?_⟩
  rw [spare, hd, show (L v).card = 3 by omega]
  norm_num

end Endpoint.Multi
