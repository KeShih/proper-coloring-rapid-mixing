import Endpoint.DoubleConnected

/-! # Collapsing the path through a vertex of degree two -/

open Finset

namespace Endpoint.Multi

variable {V : Type*} [DecidableEq V] (M : Multi V) (v : V)

/-- Two distinct neighbors, each incident with a single edge. -/
structure TwoNeighbors (x y : {i : V // i ≠ v}) : Prop where
  ne : x ≠ y
  mult : ∀ i, M.mult v i = if i = x.val ∨ i = y.val then 1 else 0

variable {M v} {x y : {i : V // i ≠ v}}

lemma TwoNeighbors.adj (hn : M.TwoNeighbors v x y) (i : V) :
    M.support.Adj v i ↔ i = x.val ∨ i = y.val := by
  rw [support_adj, hn.mult]
  split <;> simp_all

variable (v) (h : x ≠ y)

local notation "Y" => {i : V // i ≠ v}
local notation "Z" => {i : Y // i ≠ y}
local notation "z" => (Subtype.mk x h : Z)

/-- The quotient map sends the two endpoints and their common neighbor
to the merged vertex of the contracted deletion graph. -/
def jointMap (i : V) : Z :=
  if hi : i = v then z else merge h ⟨i, hi⟩

@[simp] lemma jointMap_v : jointMap v h v = z := by simp [jointMap]

@[simp] lemma jointMap_coe (i : Y) :
    jointMap v h i.val = merge h i := by simp [jointMap, i.property]

@[simp] lemma jointMap_section (j : Z) : jointMap v h j.val.val = j := by simp

lemma jointMap_surjective : Function.Surjective (jointMap v h) :=
  fun j => ⟨j.val.val, jointMap_section v h j⟩

variable [Fintype V]

lemma jointMap_center_iff (i : V) :
    jointMap v h i = z ↔ i = v ∨ i = x.val ∨ i = y.val := by
  by_cases hi : i = v
  · simp [hi]
  let j : Y := ⟨i, hi⟩
  have h' : jointMap v h i = z ↔ j ∈ mergeFiber h z := by
    rw [mem_mergeFiber]
    exact iff_of_eq (congrArg (· = z) (jointMap_coe v h j))
  rw [h', mergeFiber_eq, if_pos rfl]
  simp [hi, Subtype.ext_iff, j]

lemma jointMap_other_iff {j : Z} (hj : j ≠ z) (i : V) :
    jointMap v h i = j ↔ i = j.val.val := by
  refine ⟨fun he => ?_, fun he => he.symm ▸ jointMap_section v h j⟩
  have hi : i ≠ v := fun hi => hj (he.symm.trans (by simp [hi]))
  let a : Y := ⟨i, hi⟩
  have ha : a ∈ mergeFiber h j := (mem_mergeFiber ..).mpr ((jointMap_coe v h a).symm.trans he)
  rw [mergeFiber_eq, if_neg (show j.val ≠ x from fun e => hj (Subtype.ext e)),
    mem_singleton] at ha
  exact congrArg Subtype.val ha

/-- Preimage of a vertex set under the three-vertex contraction. -/
def joined (d : Finset Z) : Finset V :=
  univ.filter fun i => jointMap v h i ∈ d

@[simp] lemma mem_joined (d : Finset Z) (i : V) :
    i ∈ joined v h d ↔ jointMap v h i ∈ d := by simp [joined]

lemma joined_injective : Function.Injective (joined v h) := by
  intro d e he
  ext j
  simpa using (show j.val.val ∈ joined v h d ↔ j.val.val ∈ joined v h e by rw [he])

lemma joined_eq (d : Finset Z) :
    joined v h d = if z ∈ d then insert v (includeSet v (expand h d))
      else includeSet v (expand h d) := by
  ext i
  by_cases hi : i = v
  · subst i
    split <;> simp_all
  · let j : Y := ⟨i, hi⟩
    change j.val ∈ joined v h d ↔ j.val ∈ _
    split <;> simp [j.property]

variable (hn : M.TwoNeighbors v x y) (hxy : ¬ (M.delete v).support.Adj x y)

include hn in
theorem jointMap_edge (i j : V) (ha : M.support.Adj i j) :
    jointMap v h i = jointMap v h j ∨
    ((M.delete v).contract h hxy).support.Adj (jointMap v h i) (jointMap v h j) := by
  by_cases hi : i = v
  · rw [hi] at ha ⊢
    left
    exact (jointMap_v v h).trans ((jointMap_center_iff v h j).mpr
      (Or.inr ((hn.adj j).mp ha))).symm
  by_cases hj : j = v
  · rw [hj] at ha ⊢
    left
    exact ((jointMap_center_iff v h i).mpr (Or.inr ((hn.adj i).mp ha.symm))).trans
      (jointMap_v v h).symm
  right
  apply ((M.delete v).adj_contract h hxy _ _).mpr
  exact ⟨⟨i, hi⟩, (mem_mergeFiber ..).mpr (jointMap_coe v h ⟨i, hi⟩).symm,
    ⟨j, hj⟩, (mem_mergeFiber ..).mpr (jointMap_coe v h ⟨j, hj⟩).symm, ha⟩

theorem jointMap_lift (u w : Z) (ha : ((M.delete v).contract h hxy).support.Adj u w) :
    ∃ i j, jointMap v h i = u ∧ jointMap v h j = w ∧ M.support.Adj i j := by
  obtain ⟨i, hi, j, hj, hij⟩ := ((M.delete v).adj_contract h hxy u w).mp ha
  exact ⟨i.val, j.val, (jointMap_coe v h i).trans ((mem_mergeFiber ..).mp hi),
    (jointMap_coe v h j).trans ((mem_mergeFiber ..).mp hj), hij⟩

include hn in
theorem jointMap_fiber (u : Z) (P : V → Prop)
    (hp : ∀ i j, jointMap v h i = u → jointMap v h j = u → M.support.Adj i j → P i → P j)
    (i j : V) (hi : jointMap v h i = u) (hj : jointMap v h j = u) (hpi : P i) : P j := by
  by_cases hu : u = z
  · rw [hu] at hi hj hp
    have hv : P v := by
      rcases (jointMap_center_iff v h i).mp hi with he | he
      · exact he ▸ hpi
      · exact hp i v hi (jointMap_v v h) ((hn.adj i).mpr he).symm hpi
    rcases (jointMap_center_iff v h j).mp hj with he | he
    · exact he.symm ▸ hv
    · exact hp v j (jointMap_v v h) hj ((hn.adj j).mpr he) hv
  have he := ((jointMap_other_iff v h hu i).mp hi).trans
    ((jointMap_other_iff v h hu j).mp hj).symm
  exact he ▸ hpi

include hn in
theorem connected_joined (d : Finset Z) :
    (M.support.induce (↑(joined v h d) : Set V)).Connected ↔
      (((M.delete v).contract h hxy).support.induce (↑d : Set Z)).Connected :=
  connected_preimage_iff _ (jointMap_surjective v h) (jointMap_edge v h hn hxy)
    (jointMap_lift v h hxy) (jointMap_fiber v h hn) _ _ (mem_joined v h d)

end Endpoint.Multi
