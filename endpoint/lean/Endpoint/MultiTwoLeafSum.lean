import Endpoint.MultiTwoLeafDef

/-! # Splitting the counting sum at a two-color multigraph leaf -/

open Finset ColoringFiveQuarters Endpoint.Forest
open Endpoint.Palette.TwoLeaf (pinList)
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {L : V → Finset ℕ} {v : V} {x : {i : V // i ≠ v}}
  {T p : Finset ℕ} {α β γ : ℕ}

local notation "Y" => {i : V // i ≠ v}
local notation "X" => {s // s ∈ Ω (support M) L}
local notation "N" => (delete M v)
local notation "J" => (L ∘ Subtype.val)
local notation "U" => {u // u ∈ Ω (support N) J}
local notation "U'" => {u // u ∈ Ω (support N) (pinList J x γ)}
local notation "π" => (offCenter (M := M) (L := L) v)

/-- Put a member of the current pair first. At least one leaf color belongs
to the pair because only one color of the palette is outside the list. -/
private lemma order_leaf_pair (hT : T = {α,β,γ}) (ha : α ≠ β)
    (hp : p ∈ T.powersetCard 2) :
    ∃ a b, ({α,β} : Finset ℕ) = {a,b} ∧ a ≠ b ∧ a ∈ p := by
  by_cases h : α ∈ p
  · exact ⟨α,β,rfl,ha,h⟩
  refine ⟨β,α,pair_comm _ _,ha.symm,?_⟩
  by_contra h'
  obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hp
  have hsub : p ⊆ {γ} := by
    intro j hj
    have hmem := hs hj
    rw [hT,mem_insert,mem_insert,mem_singleton] at hmem
    exact mem_singleton.mpr ((hmem.resolve_left (fun e => h (e ▸ hj))).resolve_left
      (fun e => h' (e ▸ hj)))
  have := card_le_card hsub
  simp [hcard] at this

private lemma pair_subset {Q : Finset ℕ} {a b : ℕ} (hp : p.card = 2) (hab : a ≠ b)
    (ha : a ∈ Q) (hb : b ∈ Q) (hpa : a ∈ p) (hpb : b ∈ p) : p ⊆ Q := by
  have he : ({a,b} : Finset ℕ) = p := eq_of_subset_of_card_le
    (insert_subset hpa (singleton_subset_iff.mpr hpb)) (by simp [hp,hab])
  rw [← he]
  exact insert_subset ha (singleton_subset_iff.mpr hb)

/-- When both colors are legal, the two insertions exhaust the fiber. -/
private lemma two_insertions (hn : M.OneNeighbor v x) (u : U) {a b : ℕ}
    (h : L v = {a,b}) (hab : a ≠ b) (hu : u.val x ∉ L v) :
    ∃ s t : X, s ≠ t ∧ fiber π u = {s,t} ∧ s.val v = a ∧ t.val v = b := by
  have he : M.extensionColors L v u = {a,b} := by
    rw [M.extensionColors_leaf L v x hn.adj u, erase_eq_of_notMem hu,h]
  have hex (c : ℕ) (hc : c ∈ M.extensionColors L v u) :
      ∃ s ∈ fiber π u, s.val v = c := by
    obtain ⟨s,hs⟩ := (M.offCenterEquiv L v u).surjective ⟨c,hc⟩
    exact ⟨s.val,s.property,congrArg Subtype.val hs⟩
  obtain ⟨s,hs,hs'⟩ := hex a (by simp [he])
  obtain ⟨t,ht,ht'⟩ := hex b (by simp [he])
  have hst : s ≠ t := by rintro rfl; exact hab (hs'.symm.trans ht')
  refine ⟨s,t,hst,?_,hs',ht'⟩
  exact (eq_of_subset_of_card_le (insert_subset hs (singleton_subset_iff.mpr ht))
    (by rw [M.offCenter_count L v u,he,card_pair hab,card_pair hst])).symm

/-- The pinned child accounts for the extra extension precisely when
the neighbor uses the third color. -/
theorem sumTwoLeaf (hn : M.OneNeighbor v x) (hL : ∀ i, L i ⊆ T)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : L v = {α,β}) (hp : p ∈ T.powersetCard 2)
    (F : X → ℝ) (G : U → ℝ) (G' : U' → ℝ)
    (hfg : ∀ s : X, ∀ u : U, (∀ j : Y, s.val j.val = u.val j) →
      (s.val v ∉ p ∨ s.val x.val ∉ p ∨ p ⊆ L v) → F s = G u)
    (hfg' : ∀ s : X, ∀ u : U', (∀ j : Y, s.val j.val = u.val j) → s.val v ∈ p →
      (¬ p ⊆ L v ∨ s.val x.val ∉ p) → F s = G' u) :
    ∑ s, F s = ∑ u, G u + ∑ u, G' u := by
  let A (u : U) := (∑ s ∈ fiber π u, F s) - G u
  have hπ (s : X) (u : U) (hs : s ∈ fiber π u) (j : Y) : s.val j.val = u.val j :=
    congrArg (fun z : U => z.val j) (mem_filter.mp hs).2
  have hp2 := (mem_powersetCard.mp hp).2
  have hoff (u : U) (hu : u.val x ≠ γ) : A u = 0 := by
    have hx : u.val x ∈ L v := by
      have hm := hL x.val (((mem_Ω_iff ..).mp u.property).1 x)
      simpa [hl,hT,hu] using hm
    have hc : (fiber π u).card = 1 := by
      rw [M.offCenter_count L v u,M.extensionColors_leaf L v x hn.adj u,
        card_erase_of_mem hx,hl,card_pair ha]
    obtain ⟨s,hs⟩ := card_eq_one.mp hc
    have hm : s ∈ fiber π u := by simp [hs]
    have hreg : F s = G u := by
      apply hfg s u (hπ s u hm)
      by_cases hv : s.val v ∈ p
      · by_cases hi : s.val x.val ∈ p
        · obtain ⟨hl',he⟩ := (mem_Ω_iff ..).mp s.property
          exact .inr (.inr (pair_subset hp2 (he _ _ ((hn.adj x.val).mpr rfl))
            (hl' v) (by rw [hπ s u hm x]; exact hx) hv hi))
        · exact .inr (.inl hi)
      · exact .inl hv
    unfold A
    rw [hs,sum_singleton,hreg,sub_self]
  have hon (u : U') : A ((N).unpin J x γ u) = G' u := by
    let t := (N).unpin J x γ u
    have hγ : γ ∉ L v := by simp [hl,hb.symm,hg.symm]
    have ht : t.val x = γ := (N).unpin_color J x γ u
    obtain ⟨a,b,h,hab,hpa⟩ := order_leaf_pair hT ha hp
    obtain ⟨s,r,hsr,hf,hs,hr⟩ := two_insertions hn t (hl.trans h) hab (ht.symm ▸ hγ)
    have hs' := hπ s t (by simp [hf])
    have hr' := hπ r t (by simp [hf])
    have hpin : F s = G' u := by
      apply hfg' s u hs' (hs.symm ▸ hpa)
      rw [hs' x,ht]
      by_cases hsub : p ⊆ L v
      · exact .inr fun h => hγ (hsub h)
      · exact .inl hsub
    have hreg : F r = G t := by
      apply hfg r t hr'
      rw [hr]
      by_cases hpb : b ∈ p
      · exact .inr (.inr (pair_subset hp2 hab (by simp [hl.trans h]) (by simp [hl.trans h])
          hpa hpb))
      · exact .inl hpb
    change (∑ s ∈ fiber π t, F s) - G t = G' u
    rw [hf,sum_insert (by simpa using hsr),sum_singleton,hpin,hreg,add_sub_cancel_right]
  have he : (∑ u, A u) = ∑ u, G' u := by
    rw [← sum_subset (subset_univ (univ.filter (fun u : U => u.val x = γ)))
      (fun u _ h => hoff u (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))),
      ← (N).sum_unpin J x γ A]
    exact sum_congr rfl fun u _ => hon u
  have hf : (∑ u, ∑ s ∈ fiber π u, F s) = ∑ s, F s := sum_fiberwise univ π F
  unfold A at he
  rw [sum_sub_distrib] at he
  exact hf.symm.trans ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

end Endpoint.Multi
