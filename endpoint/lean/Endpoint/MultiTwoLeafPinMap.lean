import Endpoint.TwoLeafGraph
import Endpoint.MultiTree

/-! # Forgetting a one-site list restriction -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Palette.TwoLeaf

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (M : Multi V) (L : V → Finset ℕ) (i : V) (γ : ℕ)

local notation "X" => {z // z ∈ Ω M.support L}
local notation "Y" => {z // z ∈ Ω M.support (pinList L i γ)}

lemma mem_Ω_pinList (z : V → ℕ) :
    z ∈ Ω M.support (pinList L i γ) ↔ z ∈ Ω M.support L ∧ z i = γ := by
  simpa [pinned] using mem_pinned_pinList M.support L univ z i γ z

def unpin (y : Y) : X := ⟨y.val,((M.mem_Ω_pinList L i γ y.val).mp y.property).1⟩

@[simp] lemma unpin_val (y : Y) : (M.unpin L i γ y).val = y.val := rfl

lemma unpin_color (y : Y) : y.val i = γ :=
  ((M.mem_Ω_pinList L i γ y.val).mp y.property).2

def unpinEquiv : Y ≃ ↥(univ.filter (fun z : X => z.val i = γ)) where
  toFun y := ⟨M.unpin L i γ y,mem_filter.mpr ⟨mem_univ _,M.unpin_color L i γ y⟩⟩
  invFun z := ⟨z.val.val,(M.mem_Ω_pinList L i γ z.val.val).mpr
    ⟨z.val.property,(mem_filter.mp z.property).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_unpin (f : X → ℝ) :
    ∑ y : Y, f (M.unpin L i γ y) = ∑ x : X with x.val i = γ, f x := by
  rw [← sum_coe_sort (univ.filter (fun z : X => z.val i = γ))]
  exact Fintype.sum_equiv (M.unpinEquiv L i γ) (fun y => f (M.unpin L i γ y))
    (fun z => f z.val) (fun _ => rfl)

lemma active_pinList_iff {z : V → ℕ} {a b : ℕ} (hab : a ≠ b) (d : Finset V) :
    M.Active (pinList L i γ) z a b d ↔ M.Active L z a b d ∧ i ∉ d := by
  rw [M.active_iff, M.active_iff, active_pinList hab]
  exact and_right_comm

end

end Endpoint.Multi
