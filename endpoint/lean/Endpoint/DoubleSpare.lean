import Endpoint.DoubleActive

/-! # Spare corrections for deletion and contraction -/

open Finset

namespace Endpoint.Multi

variable {V C : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (v : V) (L : V → Finset C)

local notation "Y" => {i : V // i ≠ v}

/-- Removing the center raises the summed spare of a set by exactly the
number of its edges to the center, counted with multiplicity. -/
theorem spare_includeSet (d : Finset Y) :
    ∑ i ∈ includeSet v d, M.spare L i =
      (∑ i ∈ d, (M.delete v).spare (fun j => L j.val) i) - M.deg (includeSet v d) v := by
  have he (i : Y) : M.spare L i.val =
      (M.delete v).spare (fun j => L j.val) i - M.mult v i.val := by
    rw [spare_delete, M.symm v i.val, add_sub_cancel_right]
  rw [sum_includeSet, deg, sum_includeSet]
  simp_rw [he, sum_sub_distrib, Nat.cast_sum]

lemma spare_insert_center (d : Finset Y) :
    ∑ i ∈ insert v (includeSet v d), M.spare L i =
      M.spare L v + ((∑ i ∈ d, (M.delete v).spare (fun j => L j.val) i) -
        M.deg (includeSet v d) v) := by
  rw [sum_insert (notMem_includeSet _ _), spare_includeSet]

variable {M} [DecidableEq C] {x y : {i : V // i ≠ v}} (h : x ≠ y)
  (hxy : ¬ (M.delete v).support.Adj x y)

local notation "Z" => {i : Y // i ≠ y}
local notation "z" => (Subtype.mk x h : Z)

theorem spare_expand (d : Finset Z) :
    ∑ i ∈ expand h d, (M.delete v).spare (fun j => L j.val) i =
      (∑ j ∈ d, ((M.delete v).contract h hxy).spare (contractList h (fun i => L i.val)) j) +
        if z ∈ d then ((L x.val ∪ L y.val).card : ℝ) else 0 := by
  have he (j : Z) : contractMass h ((M.delete v).spare (fun i => L i.val)) j =
      ((M.delete v).contract h hxy).spare (contractList h (fun i => L i.val)) j +
        if j = z then ((L x.val ∪ L y.val).card : ℝ) else 0 := by
    rw [contractMass_eq, spare_contract]
    simp only [Subtype.ext_iff]
    split <;> ring
  rw [← sum_contractMass]
  simp only [he, sum_add_distrib, sum_ite_eq']

variable (hn : M.TwoNeighbors v x y)

include hn in
/-- For a center of spare one, the net numerator change at the merged
component is the size of the union of the endpoint lists minus one. -/
theorem spare_joined (hsv : M.spare L v = 1) (d : Finset Z) :
    ∑ i ∈ joined v h d, M.spare L i =
      (∑ j ∈ d, ((M.delete v).contract h hxy).spare (contractList h (fun i => L i.val)) j) +
        if z ∈ d then ((L x.val ∪ L y.val).card : ℝ) - 1 else 0 := by
  rw [joined_eq]
  split
  · rename_i hd
    rw [spare_insert_center, spare_expand v L h hxy, if_pos hd, hsv, hn.deg]
    simp [hd]
    ring
  · rename_i hd
    rw [spare_includeSet, spare_expand v L h hxy, if_neg hd, hn.deg]
    simp [hd]

include hn in
theorem spare_joined_le (hsv : M.spare L v = 1) (T : Finset C) (hT : T.card ≤ 3)
    (hL : ∀ i, L i ⊆ T) (d : Finset Z) :
    ∑ i ∈ joined v h d, M.spare L i ≤
      (∑ j ∈ d, ((M.delete v).contract h hxy).spare (contractList h (fun i => L i.val)) j) +
        if z ∈ d then 2 else 0 := by
  rw [spare_joined v L h hxy hn hsv]
  apply add_le_add_right
  split
  · have hc : ((L x.val ∪ L y.val).card : ℝ) ≤ 3 := by
      exact_mod_cast (card_le_card (union_subset (hL x.val) (hL y.val))).trans hT
    linarith
  · exact le_rfl

end Endpoint.Multi
