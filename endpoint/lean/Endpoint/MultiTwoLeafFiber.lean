import Endpoint.MultiTwoLeafMix

/-! # One or two extensions of a coloring at a two-color leaf -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning
open Endpoint.Palette.LeafEnergy
open Endpoint.Palette.TwoLeaf (pinList)
open scoped Classical

namespace Endpoint.Multi

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {M : Multi V} {v : V}
  {L : V → Finset ℕ} {x : {i : V // i ≠ v}} {p T : Finset ℕ} {a b α β γ : ℕ}
  (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)

local notation "Y" => {i : V // i ≠ v}
local notation "N" => (M.delete v)
local notation "J" => (L ∘ Subtype.val)
local notation "K" => (pinList J x γ)
local notation "X" => {s // s ∈ Ω M.support L}
local notation "U" => {s // s ∈ Ω (support N) J}
local notation "U'" => {s // s ∈ Ω (support N) K}

local notation "π" => (offCenter (M := M) (L := L) v)

variable (hn : M.OneNeighbor v x) (hL : ∀ i, L i ⊆ T) (hT : T = {α,β,γ})
  (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ) (hl : L v = {α,β})

include hn hL hT ha hl in
theorem oneColor_ext (u : U) (hu : u.val x ≠ γ) : (fiber π u).card = 1 := by
  have h := hL x.val (((mem_Ω_iff ..).mp u.property).1 x)
  rw [hT] at h
  simp only [mem_insert,mem_singleton] at h
  rw [offCenter_count, extensionColors_leaf _ _ _ x hn.adj,hl]
  rcases h with h | h | h
  · rw [h]
    simp [ha]
  · rw [h]
    simp [ha,ha.symm]
  · exact (hu h).elim

include hn ha hb hg hl in
theorem twoColor_ext (u : U) (hu : u.val x = γ) :
    ∃ s t : X, s ≠ t ∧ fiber π u = {s,t} ∧ s.val v = α ∧ t.val v = β := by
  have he : M.extensionColors L v u = {α,β} := by
    rw [extensionColors_leaf _ _ _ x hn.adj,hl,hu,erase_eq_of_notMem]
    simp [hb.symm,hg.symm]
  let Z := M.offCenterEquiv L v u
  let s := Z.symm ⟨α,by rw [he]; simp⟩
  let t := Z.symm ⟨β,by rw [he]; simp⟩
  have hs : s.val.val v = α := congrArg Subtype.val (Z.apply_symm_apply _)
  have ht : t.val.val v = β := congrArg Subtype.val (Z.apply_symm_apply _)
  have hne : s.val ≠ t.val := fun h => ha (hs.symm.trans ((congrArg
    (fun z : X => z.val v) h).trans ht))
  refine ⟨s.val,t.val,hne,?_,hs,ht⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset s.property (singleton_subset_iff.mpr t.property))
  rw [offCenter_count,he,card_pair ha,card_pair hne]

include hn hL hT ha hb hg hl in
theorem offCenter_two_surjective : Function.Surjective π := by
  intro u
  have h : (fiber π u).Nonempty := by
    by_cases hu : u.val x = γ
    · obtain ⟨s,t,_,hs,_⟩ := twoColor_ext hn ha hb hg hl u hu
      exact ⟨s,by simp [hs]⟩
    · exact card_pos.mp (by rw [oneColor_ext hn hL hT ha hl u hu]; exact Nat.one_pos)
  obtain ⟨s,hs⟩ := h
  exact ⟨s,(mem_filter.mp hs).2⟩

end
end Endpoint.Multi
