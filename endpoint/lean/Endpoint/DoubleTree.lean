import Endpoint.DoubleMap

/-! # Edge counts, tree status, and mass under the path contraction -/

open Finset

namespace Endpoint.Multi

variable {V : Type*} [DecidableEq V] (M : Multi V) (v : V)

lemma twiceEdges_insert (d : Finset V) (hv : v ∉ d) :
    M.twiceEdges (insert v d) = M.twiceEdges d + 2 * M.deg d v := by
  have hadd (i : V) : M.deg (insert v d) i = M.mult i v + M.deg d i := sum_insert hv
  have hs : ∑ i ∈ d, M.mult i v = M.deg d v := sum_congr rfl fun i _ => M.symm i v
  unfold twiceEdges
  rw [sum_insert hv]
  simp_rw [hadd]
  rw [M.loopless, sum_add_distrib, hs]
  omega

variable {M v} {x y : {i : V // i ≠ v}}

lemma TwoNeighbors.deg (hn : M.TwoNeighbors v x y) (d : Finset V) :
    M.deg d v = (if x.val ∈ d then 1 else 0) + (if y.val ∈ d then 1 else 0) := by
  have hne : x.val ≠ y.val := fun h => hn.ne (Subtype.ext h)
  have hm (i : V) : M.mult v i = (if i = x.val then 1 else 0) +
      (if i = y.val then 1 else 0) := by
    rw [hn.mult]
    by_cases he : i = x.val
    · simp [he, hne]
    · simp [he]
  simp only [Multi.deg, hm, sum_add_distrib, sum_ite_eq']

variable [Fintype V]

lemma TwoNeighbors.degree (hn : M.TwoNeighbors v x y) : M.degree v = 2 := by
  simp [Multi.degree, hn.deg]

variable (v) (h : x ≠ y)

local notation "Y" => {i : V // i ≠ v}
local notation "Z" => {i : Y // i ≠ y}
local notation "z" => (Subtype.mk x h : Z)

theorem card_joined (d : Finset Z) :
    (joined v h d).card = d.card + if z ∈ d then 2 else 0 := by
  rw [joined_eq]
  split
  · rename_i hd
    rw [card_insert_of_notMem (notMem_includeSet _ _), card_includeSet, card_expand,
      if_pos hd]
  · rename_i hd
    rw [card_includeSet, card_expand, if_neg hd]

theorem sum_joined (d : Finset Z) (f : V → ℝ) :
    ∑ i ∈ joined v h d, f i =
      (∑ j ∈ d, contractMass h (fun i => f i.val) j) + if z ∈ d then f v else 0 := by
  rw [joined_eq, sum_contractMass]
  split
  · rw [sum_insert (notMem_includeSet _ _), sum_includeSet, add_comm]
  · rw [sum_includeSet, add_zero]

/-- A center of zero mass does not alter the sum on any marked set. -/
theorem mass_joined (d : Finset Z) {w : V → ℝ} (hw : w v = 0) :
    ∑ i ∈ joined v h d, w i = ∑ j ∈ d, contractMass h (fun i => w i.val) j := by
  simp [sum_joined, hw]

variable (hn : M.TwoNeighbors v x y) (hxy : ¬ (M.delete v).support.Adj x y)

include hn in
theorem twiceEdges_joined (d : Finset Z) :
    M.twiceEdges (joined v h d) =
      ((M.delete v).contract h hxy).twiceEdges d + if z ∈ d then 4 else 0 := by
  rw [joined_eq, twiceEdges_contract, twiceEdges_delete]
  split
  · rename_i hd
    rw [twiceEdges_insert _ _ _ (notMem_includeSet _ _), hn.deg]
    simp [hd]
  · rw [add_zero]

include hn in
theorem tree_joined (d : Finset Z) :
    M.Tree (joined v h d) ↔ ((M.delete v).contract h hxy).Tree d := by
  rw [Tree, Tree, connected_joined v h hn hxy, twiceEdges_joined v h hn hxy, card_joined]
  refine and_congr_right fun _ => ?_
  split <;> omega

/-- Joining endpoints that are already connected makes a cycle.
The counting argument also covers a two-edge path becoming parallel edges. -/
theorem not_tree_contract_connected (d : Finset Z) (hd : z ∈ d)
    (hc : ((M.delete v).support.induce (↑(expand h d) : Set Y)).Connected) :
    ¬ ((M.delete v).contract h hxy).Tree d := by
  intro ht
  have hc' := hc.card_vert_le_card_edgeSet_add_one
  have hcard : Nat.card (↑(expand h d) : Set Y) = (expand h d).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [hcard, card_expand, if_pos hd] at hc'
  have he := ht.2
  rw [twiceEdges_contract, twiceEdges_eq] at he
  omega

end Endpoint.Multi
