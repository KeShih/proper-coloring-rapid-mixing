import Endpoint.MultiLeafCount
import Endpoint.DoubleAction
import Endpoint.MultiTwoLeafPinMap
import Endpoint.LeafEnergyTransfer

/-! # Degree-one vertices and pair costs in the multigraph induction -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V) (v : V)

local notation "Y" => {i : V // i ≠ v}

def OneNeighbor (x : Y) : Prop := ∀ j, M.mult v j = if j = x.val then 1 else 0

theorem degree_one_cases (hd : M.degree v = 1) : ∃ x : Y, M.OneNeighbor v x := by
  obtain ⟨x, hx⟩ := M.unique_leaf_neighbor v hd
  refine ⟨x, fun j => ?_⟩
  have hle : M.mult v j ≤ M.degree v := single_le_sum (f := M.mult v)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hj := hx j
  rw [support_adj] at hj
  split
  · rename_i he
    have := hj.mpr he
    omega
  · rename_i he
    exact Nat.eq_zero_of_not_pos (mt hj.mp he)

noncomputable def assigned (L : V → Finset ℕ) (σ : V → ℕ) (i : V) (p : Finset ℕ)
    (w : V → ℝ) (f : ↥(Ω M.support L) → ℝ) : ℝ :=
  ∑ k ∈ M.pairRows L σ p with i ∈ chooseMin w (M.trees L σ k),
    (slow (M.rows L σ) (M.weight L σ w) f k)^2

variable {M v} {x : {i : V // i ≠ v}} {s : V → ℕ} {u : {i : V // i ≠ v} → ℕ} {p : Finset ℕ}

omit [Fintype V] in
theorem OneNeighbor.adj (hn : M.OneNeighbor v x) (i : V) :
    M.support.Adj v i ↔ i = x.val := by
  rw [support_adj, hn i]
  by_cases h : i = x.val <;> simp [h]

theorem OneNeighbor.degree (hn : M.OneNeighbor v x) : M.degree v = 1 := by
  simp [Multi.degree, deg, show ∀ i, M.mult v i = if i = x.val then 1 else 0 from hn]

omit [Fintype V] in
theorem OneNeighbor.leafMatch (hn : M.OneNeighbor v x)
    (hc : ∀ i : Y, s i.val = u i) (hv : s v ∈ p) (hx : s x.val ∈ p) :
    LeafMatch M v x p s u := by
  refine ⟨hc, hv, fun i => ?_, by rw [hn _, if_pos rfl]⟩
  rw [hn.adj]
  exact ⟨And.left, fun he => ⟨he, he.symm ▸ hx⟩⟩

end Endpoint.Multi
