import Endpoint.LeafEnergyGraph
import Endpoint.LeafEnergyProject

/-! # The two extension states of a leaf with a two-color list -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.LeafEnergy

namespace Endpoint.Palette.TwoLeaf

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)
  (v : V) (c : ℕ) (i : V) (γ : ℕ)

/-- Intersecting the list also handles a pin to an unavailable color. -/
def pinList (j : V) : Finset ℕ := if j = i then L j ∩ {γ} else L j

local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "Y" => {y // y ∈ child G L s σ T e v c}
local notation "Y'" => {y // y ∈ child G (pinList L i γ) s σ T e v c}

/-- The states of the child in which the neighbor uses the third color. -/
def doubles : Finset Y := univ.filter fun y => y.val.val i = γ

@[simp] lemma mem_doubles (y : Y) : y ∈ doubles G L s σ T e v c i γ ↔ y.val.val i = γ := by
  simp [doubles]

lemma mem_pinned_pinList (z : V → ℕ) :
    z ∈ pinned G (pinList L i γ) s σ ↔ z ∈ pinned G L s σ ∧ z i = γ := by
  simp only [pinned,mem_filter,mem_Ω_iff]
  constructor
  · rintro ⟨⟨hl,hp⟩,he⟩
    refine ⟨⟨⟨fun j => ?_,hp⟩,he⟩,?_⟩
    · by_cases hji : j = i
      · exact (mem_inter.mp (by simpa only [pinList,if_pos hji] using hl j :
          z j ∈ L j ∩ {γ})).1
      · simpa [pinList,hji] using hl j
    · exact (show z i ∈ L i ∧ z i = γ by simpa [pinList] using hl i).2
  · rintro ⟨⟨⟨hl,hp⟩,he⟩,hi⟩
    refine ⟨⟨fun j => ?_,hp⟩,he⟩
    by_cases hji : j = i
    · subst j
      simp [pinList,hi,show γ ∈ L i from hi ▸ hl i]
    · simpa [pinList,hji] using hl j

/-- The pinned child has precisely the unpinned states with two extensions. -/
def pinEquiv : Y' ≃ ↥(doubles G L s σ T e v c i γ) where
  toFun y :=
    let h := (mem_pinned_pinList (G.deleteIncidenceSet v) L (s.erase v)
      (Function.update σ v c) i γ y.val.val).mp y.val.property
    ⟨⟨⟨y.val.val,h.1⟩,mem_sector.mpr ((mem_sector (x := y.val)).mp y.property)⟩,
      (mem_doubles G L s σ T e v c i γ _).mpr h.2⟩
  invFun y :=
    ⟨⟨y.val.val.val,(mem_pinned_pinList (G.deleteIncidenceSet v) L (s.erase v)
      (Function.update σ v c) i γ y.val.val.val).mpr
        ⟨y.val.val.property,(mem_doubles G L s σ T e v c i γ _).mp y.property⟩⟩,
      mem_sector.mpr ((mem_sector (x := y.val.val)).mp y.val.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma pinEquiv_apply (y : Y') :
    (pinEquiv G L s σ T e v c i γ y).val.val.val = y.val.val := rfl

@[simp] lemma pinEquiv_symm_apply (y : ↥(doubles G L s σ T e v c i γ)) :
    ((pinEquiv G L s σ T e v c i γ).symm y).val.val = y.val.val.val := rfl

variable {G L s σ T e v c i γ}

omit [Fintype V] [DecidableRel G.Adj] in
lemma active_pinList {z : V → ℕ} {a b : ℕ} (hab : a ≠ b) (d : Finset V) :
    Cube.Active G (pinList L i γ) s z a b d ↔ Cube.Active G L s z a b d ∧ i ∉ d := by
  constructor
  · intro h
    have hi : i ∉ d := by
      intro h'
      obtain ⟨_,ha,hb⟩ := h.2.2.1 i h'
      simp [pinList] at ha hb
      exact hab (ha.2.trans hb.2.symm)
    refine ⟨⟨h.1,h.2.1,fun j hj => ?_,h.2.2.2⟩,hi⟩
    have hn : j ≠ i := fun he => hi (he ▸ hj)
    simpa only [pinList,if_neg hn] using h.2.2.1 j hj
  · rintro ⟨h,hi⟩
    refine ⟨h.1,h.2.1,fun j hj => ?_,h.2.2.2⟩
    have hn : j ≠ i := fun he => hi (he ▸ hj)
    simpa only [pinList,if_neg hn] using h.2.2.1 j hj

variable {α β : ℕ}

/-- Exact choice set as a function of the neighbor's color. -/
lemma leaf_choices (hl : residual G L s σ v ∩ T = {α,β})
    (hn : sectorNeighbors G s e v = {i}) (y : Y) :
    choices y = ({α,β} : Finset ℕ).erase (y.val.val i) := by
  rw [choices,hl,hn,image_singleton]
  ext a; simp [and_comm]

lemma neighbor_color (hn : sectorNeighbors G s e v = {i}) (y : Y) :
    y.val.val i ∈ T := by
  have hi : i ∈ sectorNeighbors G s e v := by simp [hn]
  obtain ⟨_,hi,he⟩ := mem_filter.mp hi
  have h : Function.update e v (some c) i = none := by
    rw [Function.update_of_ne hi.ne.symm,he]
  exact (live_of_key h y).2

lemma card_reduce (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β})
    (hn : sectorNeighbors G s e v = {i}) (y : Y) :
    (fiber (reduce hc : P → Y) y).card =
      if y ∈ doubles G L s σ T e v c i γ then 2 else 1 := by
  rw [← card_image_of_injOn (choices_inj hc y), choices_image hv hvs hc, leaf_choices hl hn]
  have hy : y.val.val i ∈ ({α,β,γ} : Finset ℕ) := hT ▸ neighbor_color hn y
  rw [mem_insert,mem_insert,mem_singleton] at hy
  rcases hy with he | he | he <;>
    simp [mem_doubles,he,ha,hb,hg,Ne.symm ha,Ne.symm hb,Ne.symm hg]

lemma two_extensions (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β})
    (hn : sectorNeighbors G s e v = {i}) (y : Y)
    (hy : y ∈ doubles G L s σ T e v c i γ) :
    ∃ x x' : P, x ≠ x' ∧ fiber (reduce hc : P → Y) y = {x,x'} ∧
      x.val.val v = α ∧ x'.val.val v = β := by
  have he := (mem_doubles ..).mp hy
  have hch : choices y = {α,β} := by
    rw [leaf_choices hl hn,he,erase_eq_of_notMem]
    simp [Ne.symm hb,Ne.symm hg]
  obtain ⟨x,hx,hα⟩ := lift_color hv hvs hc y (show α ∈ choices y by simp [hch])
  obtain ⟨x',hx',hβ⟩ := lift_color hv hvs hc y (show β ∈ choices y by simp [hch])
  have hne : x ≠ x' := by rintro rfl; exact ha (hα.symm.trans hβ)
  refine ⟨x,x',hne,eq_of_subset_of_card_le ?_ ?_ |>.symm,hα,hβ⟩
  · exact insert_subset (mem_filter.mpr ⟨mem_univ _,hx⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hx'⟩))
  · rw [← card_image_of_injOn (choices_inj hc y), choices_image hv hvs hc,hch]
    simp [ha,hne]

end
end Endpoint.Palette.TwoLeaf
