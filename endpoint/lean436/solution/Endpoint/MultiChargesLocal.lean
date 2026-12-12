import Endpoint.DoubleAction

/-! # Spare sums for the degree-two component maps -/

open Finset

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V} {v : V}
  {x y : {i : V // i ≠ v}} {L : V → Finset ℕ} {T : Finset ℕ}

local notation "Y" => {i : V // i ≠ v}
local notation "N" => (M.delete v)
local notation "J" => (L ∘ Subtype.val)

theorem TwoNeighbors.charge_common (hn : M.TwoNeighbors v x y)
    (L : V → Finset ℕ) (A : Finset Y) :
    ∑ i ∈ includeSet v A, M.spare L i =
      (∑ i ∈ A, (N).spare (L ∘ Subtype.val) i) -
        (if x ∈ A then 1 else 0) - (if y ∈ A then 1 else 0) := by
  rw [hn.spare, sub_add_eq_sub_sub]
  rfl

/-- Parallel edges give two contributions at the same endpoint. -/
theorem ParallelNeighbor.charge_common (hn : M.ParallelNeighbor v x)
    (L : V → Finset ℕ) (A : Finset Y) :
    ∑ i ∈ includeSet v A, M.spare L i =
      (∑ i ∈ A, (N).spare (L ∘ Subtype.val) i) -
        (if x ∈ A then 1 else 0) - (if x ∈ A then 1 else 0) := by
  rw [hn.spare, ← sub_add_eq_sub_sub]
  by_cases hx : x ∈ A <;> norm_num [hx,Function.comp_def]

/-- Reattaching the center as a leaf pays for the endpoint's degree increase. -/
theorem TwoNeighbors.charge_leaf (hn : M.TwoNeighbors v x y)
    (hL : L v = T) (hT : T.card = 3) {A : Finset Y} (hy : y ∉ A) :
    ∑ i ∈ leafSet v x A, M.spare L i = ∑ i ∈ A, (N).spare J i := by
  have hv : M.spare L v = 1 := by rw [Multi.spare, hn.degree, hL, hT]; norm_num
  exact hn.spare_leaf hv hy

local notation "Z" => {i : Y // i ≠ y}

/-- The joined component gains the union of the two endpoint lists less one. -/
theorem TwoNeighbors.charge_joined (hn : M.TwoNeighbors v x y)
    (hxy : ¬ (N).support.Adj x y) (hL : L v = T) (hT : T.card = 3)
    (A : Finset Z) :
    ∑ i ∈ Multi.joined v hn.ne A, M.spare L i =
      (∑ i ∈ A, ((N).contract hn.ne hxy).spare (contractList hn.ne J) i) +
        (((L x.val ∪ L y.val).card : ℝ) - 1) *
          (if (⟨x,hn.ne⟩ : Z) ∈ A then 1 else 0) := by
  have hv : M.spare L v = 1 := by rw [Multi.spare, hn.degree, hL, hT]; norm_num
  rw [spare_joined v L hn.ne hxy hn hv]
  split <;> simp [Function.comp_def]

/-- A pinned site outside the marked component changes neither its list
sizes nor its incident-edge count. -/
theorem ParallelNeighbor.charge_pin (hn : M.ParallelNeighbor v x)
    (L : V → Finset ℕ) (c : ℕ) {A : Finset Y} (hx : x ∉ A) :
    ∑ i ∈ includeSet v A, M.spare L i =
      ∑ i ∈ A, (N).spare (Function.update (L ∘ Subtype.val) x {c}) i := by
  rw [hn.spare, if_neg hx, sub_zero]
  refine sum_congr rfl fun i hi => ?_
  have hix : i ≠ x := by rintro rfl; exact hx hi
  simp [Multi.spare,hix]

end Endpoint.Multi
