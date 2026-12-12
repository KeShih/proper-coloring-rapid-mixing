import Endpoint.TwoLeafActive

/-! # Sum transfer for each pair at a two-color leaf -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.LeafEnergy

namespace Endpoint.Palette.TwoLeaf

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ}
  {v i : V} {c α β γ : ℕ} {p : Finset ℕ}

local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "Y" => {y // y ∈ child G L s σ T e v c}
local notation "Y'" => {y // y ∈ child G (pinList L i γ) s σ T e v c}

private lemma two_colors (hp2 : p.card = 2) {u w : ℕ}
    (huw : u ≠ w) (hu : u ∈ p) (hw : w ∈ p) {z : ℕ} (hz : z ∈ p) :
    z = u ∨ z = w := by
  have he : ({u,w} : Finset ℕ) = p := eq_of_subset_of_card_le
    (insert_subset hu (singleton_subset_iff.mpr hw)) (by simp [hp2,huw])
  simpa [← he] using hz

private lemma blocked_iff (hT : T = {α,β,γ}) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β}) (hp : p ⊆ T) (x : P) :
    Blocked G L s σ v i p x.val.val ↔
      x.val.val v ∈ p ∧ x.val.val i ∈ p ∧ γ ∈ p := by
  unfold Blocked
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra hn
    apply h
    intro a ha
    have ht := hp ha
    rw [hT,mem_insert,mem_insert,mem_singleton] at ht
    have he : a = α ∨ a = β := by
      rcases ht with h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact (hn (h' ▸ ha)).elim
    exact (mem_inter.mp (show a ∈ residual G L s σ v ∩ T by simpa [hl] using he)).1
  · intro hγ h
    have h' := mem_inter.mpr ⟨h hγ,hp hγ⟩
    simp [hl,hb.symm,hg.symm] at h'

/-- For a double fiber the extension using the member of a pair containing
the third color belongs to the pinned child. For the leaf pair either
assignment of the two extensions to the children works. -/
private lemma split_double (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β}) (hp : p ⊆ T) (hp2 : p.card = 2)
    (x x' : P) (hx : x.val.val v = α) (hx' : x'.val.val v = β)
    (hi : x.val.val i = γ) (hi' : x'.val.val i = γ) :
    (¬ Blocked G L s σ v i p x.val.val ∧
      (Blocked G L s σ v i p x'.val.val ∨ x'.val.val i ∉ p)) ∨
    (¬ Blocked G L s σ v i p x'.val.val ∧
      (Blocked G L s σ v i p x.val.val ∨ x.val.val i ∉ p)) := by
  rw [blocked_iff hT hb hg hl hp,blocked_iff hT hb hg hl hp,hx,hx',hi,hi']
  by_cases hγ : γ ∈ p
  · by_cases hα : α ∈ p
    · have hβ : β ∉ p := fun h =>
        (two_colors hp2 ha hα h hγ).elim hb.symm hg.symm
      simp [hγ,hα,hβ]
    · have hβ : β ∈ p := by
        by_contra hβ
        have hsub : p ⊆ {γ} := by
          intro a h
          have ht := hp h
          rw [hT,mem_insert,mem_insert,mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact (hα h).elim
          · exact (hβ h).elim
          · exact mem_singleton_self _
        have := card_le_card hsub
        simp [hp2] at this
      simp [hγ,hα,hβ]
  · simp [hγ]

private lemma not_blocked_single (hv : e v = none) (hc : c ∈ L v)
    (hT : T = {α,β,γ}) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β})
    (hn : sectorNeighbors G s e v = {i}) (hp : p ⊆ T) (hp2 : p.card = 2)
    (y : Y) (hy : y ∉ doubles G L s σ T e v c i γ) (x : P) (he : reduce hc x = y) :
    ¬ Blocked G L s σ v i p x.val.val := by
  have hadj := (mem_filter.mp (show i ∈ sectorNeighbors G s e v by simp [hn])).2.1
  have hne := ((mem_Ω_iff ..).mp (mem_filter.mp x.val.property).1).2 _ _ hadj
  have hx := (live_mem_residual hv x).2
  rw [hl,mem_insert,mem_singleton] at hx
  have hxγ : x.val.val v ≠ γ := hx.elim (fun h => h.symm ▸ hb) (fun h => h.symm ▸ hg)
  have hiγ : x.val.val i ≠ γ := by
    rw [(reduce_eq hc x y).mp he i hadj.ne.symm]
    exact fun h => hy ((mem_doubles ..).mpr h)
  rw [blocked_iff hT hb hg hl hp]
  rintro ⟨hx,hi,hγ⟩
  exact (two_colors hp2 hne hx hi hγ).elim hxγ.symm hiγ.symm

/-- For each pair, the ordinary and pinned children account for every
parent state once, including when the pinned child is empty. -/
theorem sum_match (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β})
    (hn : sectorNeighbors G s e v = {i}) (hp : p ⊆ T) (hp2 : p.card = 2)
    (F : P → ℝ) (F₀ : Y → ℝ) (F₁ : Y' → ℝ)
    (h₀ : ∀ x : P, ∀ y : Y, Match G L L s σ T e v c i γ p x.val y.val → F x = F₀ y)
    (h₁ : ∀ x : P, ∀ y : Y', Match G L (pinList L i γ) s σ T e v c i γ p x.val y.val →
      F x = F₁ y) :
    (∑ x, F x) = (∑ y, F₀ y) + ∑ y', F₁ y' := by
  let R : P → Y := reduce hc
  let E := doubles G L s σ T e v c i γ
  let B := pinEquiv G L s σ T e v c i γ
  let A (y : Y) := (∑ x ∈ fiber R y, F x) - F₀ y
  have hreg (x : P) (y : Y) (he : R x = y) (hn : ¬ Blocked G L s σ v i p x.val.val) :
      F x = F₀ y := h₀ x y ⟨mem_sector.mp x.property,mem_sector.mp y.property,
        (reduce_eq hc x y).mp he,Or.inl ⟨hn,rfl⟩⟩
  have hoff (y : Y) (hy : y ∉ E) : A y = 0 := by
    have hc₁ : (fiber R y).card = 1 :=
      (card_reduce hv hvs hc hT ha hb hg hl hn y).trans (if_neg hy)
    obtain ⟨x,hx⟩ := card_eq_one.mp hc₁
    have he : R x = y := (mem_filter.mp (show x ∈ fiber R y by simp [hx])).2
    unfold A
    rw [hx,sum_singleton,hreg x y he (not_blocked_single hv hc hT hb hg hl hn hp hp2 y hy x he),
      sub_self]
  have hon (y : ↥E) : A y.val = F₁ (B.symm y) := by
    obtain ⟨x,x',hne,hf,hx,hx'⟩ := two_extensions hv hvs hc ha hb hg hl hn y.val y.property
    change fiber R y.val = {x,x'} at hf
    have hα : R x = y.val := (mem_filter.mp (show x ∈ fiber R y.val by simp [hf])).2
    have hβ : R x' = y.val := (mem_filter.mp (show x' ∈ fiber R y.val by simp [hf])).2
    have hi := (mem_filter.mp (show i ∈ sectorNeighbors G s e v by simp [hn])).2.1.ne.symm
    have hγ := (mem_doubles ..).mp y.property
    have hpin (z : P) (he : R z = y.val)
        (hz : Blocked G L s σ v i p z.val.val ∨ z.val.val i ∉ p) :
        F z = F₁ (B.symm y) :=
      h₁ z (B.symm y) ⟨mem_sector.mp z.property,mem_sector.mp (B.symm y).property,
        (reduce_eq hc z y.val).mp he,Or.inr ⟨hz,rfl⟩⟩
    unfold A
    rw [hf,sum_insert (by simpa using hne),sum_singleton]
    rcases split_double hT ha hb hg hl hp hp2 x x' hx hx'
      (((reduce_eq hc x y.val).mp hα i hi).trans hγ)
      (((reduce_eq hc x' y.val).mp hβ i hi).trans hγ) with ⟨h,h'⟩|⟨h,h'⟩
    · rw [hreg x y.val hα h,hpin x' hβ h']; ring
    · rw [hreg x' y.val hβ h,hpin x hα h']; ring
  have hs : (∑ y, A y) = ∑ y', F₁ y' := by
    rw [← sum_subset (subset_univ E) (fun y _ => hoff y),← sum_coe_sort E A]
    exact Fintype.sum_equiv B.symm _ _ hon
  have hf : (∑ y, ∑ x ∈ fiber R y, F x) = ∑ x, F x := sum_fiberwise univ R F
  unfold A at hs
  rw [sum_sub_distrib,hf] at hs
  exact (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)

end Endpoint.Palette.TwoLeaf
