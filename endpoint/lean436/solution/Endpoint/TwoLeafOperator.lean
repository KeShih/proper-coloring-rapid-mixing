import Endpoint.TwoLeafProject
import Endpoint.TwoLeafActions
import Endpoint.TwoLeafFiber

/-! # Pair-current identities on the two-color leaf fibers -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.LeafEnergy
open Endpoint.Palette.Separate Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.TwoLeaf

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L L' : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T p : Finset ℕ} {e : V → Option ℕ}
  {v i : V} {α β γ c : ℕ}

local notation "H" => G.deleteIncidenceSet v
local notation "s₀" => (s.erase v)
local notation "σ₀" => (Function.update σ v c)
local notation "J" => (pinList L i γ)
local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "Y" => {y // y ∈ child G L s σ T e v c}
local notation "Y'" => {y // y ∈ child G J s σ T e v c}
local notation "E" => doubles G L s σ T e v c i γ
local notation "Z" => pinEquiv G L s σ T e v c i γ
local notation "R" => Match G L L s σ T e v c i γ
local notation "R'" => Match G L J s σ T e v c i γ
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "S₀" => {x // x ∈ pinned H L s₀ σ₀}
local notation "S₁" => {x // x ∈ pinned H J s₀ σ₀}

lemma pair_action (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hp : p ∈ T.powersetCard 2) (w : V → ℝ) (hw : w v = 0)
    (f : S → ℝ) (g : ↥(pinned H L' s₀ σ₀) → ℝ)
    (hf : ∀ x y, Match G L L' s σ T e v c i γ p x y → f x = g y)
    {x : S} {y : ↥(pinned H L' s₀ σ₀)} (hxy : Match G L L' s σ T e v c i γ p x y) :
    action G L s σ (mass G L s σ w) f p x = action H L' s₀ σ₀ (mass H L' s₀ σ₀ w) g p y := by
  have h := transport hv hn hp (factor w) f g hf hxy
  unfold mix pairRows at h
  unfold action slow
  simp_rw [div_eq_mul_inv]
  simp_rw [parent_factor w hw,tree_factor w] at h
  exact h

lemma blocked_iff (hv : e v = none) (hn : sectorNeighbors G s e v = {i})
    (hT : T = {α,β,γ}) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β}) (hp : p ∈ T.powersetCard 2) (x : P) :
    Blocked G L s σ v i p x.val.val ↔ x.val.val i = γ ∧ p = {x.val.val v,γ} := by
  have hvi := (mem_filter.mp (show i ∈ sectorNeighbors G s e v by simp [hn])).2
  have hx := (live_mem_residual hv x).2
  have hy := (live_of_key hvi.2 x).2
  have hne := ((mem_Ω_iff ..).mp (mem_filter.mp x.val.property).1).2 v i hvi.1
  have hq : (({x.val.val v,x.val.val i} : Finset ℕ)).card = 2 := by simp [hne]
  have hg : γ ∉ residual G L s σ v := by
    intro h
    have h' : γ ∈ residual G L s σ v ∩ T :=
      mem_inter.mpr ⟨h,by rw [hT]; simp⟩
    rw [hl] at h'
    simp [Ne.symm hαγ,Ne.symm hβγ] at h'
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have he := eq_of_subset_of_card_le (insert_subset h₁ (singleton_subset_iff.mpr h₂))
      (by rw [hq,(mem_powersetCard.mp hp).2])
    have hi : x.val.val i = γ := by
      by_contra hi
      have hy' : x.val.val i ∈ ({α,β,γ} : Finset ℕ) := hT ▸ hy
      have hi' : x.val.val i ∈ residual G L s σ v ∩ T := by
        rw [hl]
        simpa [hi] using hy'
      exact h₃ (he ▸ insert_subset (mem_inter.mp hx).1 (singleton_subset_iff.mpr (mem_inter.mp hi').1))
    exact ⟨hi,by rw [← hi,he]⟩
  · rintro ⟨hi,rfl⟩
    exact ⟨by simp,by simp [hi],fun h => hg (h (by simp))⟩

lemma sum_three (hT : T = {α,β,γ}) (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (F : Finset ℕ → ℝ) :
    ∑ p ∈ T.powersetCard 2, F p = F {α,β} + F {α,γ} + F {β,γ} := by
  have h₁ : ({α,γ} : Finset ℕ) ≠ {β,γ} := by
    intro h; have h' : α ∈ ({β,γ} : Finset ℕ) := by rw [← h]; simp
    simp [hαβ,hαγ] at h'
  have h₂ : ({α,β} : Finset ℕ) ≠ {β,γ} := by
    intro h; have h' : α ∈ ({β,γ} : Finset ℕ) := by rw [← h]; simp
    simp [hαβ,hαγ] at h'
  have h₃ : ({α,β} : Finset ℕ) ≠ {α,γ} := by
    intro h; have h' : β ∈ ({α,γ} : Finset ℕ) := by rw [← h]; simp
    simp [Ne.symm hαβ,hβγ] at h'
  have h : ({{α,β},{α,γ},{β,γ}} : Finset (Finset ℕ)) = T.powersetCard 2 := by
    rw [hT]
    refine eq_of_subset_of_card_le ?_ ?_
    · intro d hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl <;> rw [mem_powersetCard] <;>
        exact ⟨by intro i hi; simp at *; tauto,by simp [hαβ,hαγ,hβγ]⟩
    · rw [card_powersetCard]
      simp [h₁,h₂,h₃,hαβ,hαγ,hβγ]
  rw [← h,sum_insert (by simp [h₂,h₃]),sum_insert (by simp [h₁]),sum_singleton,add_assoc]

variable (hv : e v = none) (hc : c ∈ L v) (hT : T = {α,β,γ})
  (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
  (hl : residual G L s σ v ∩ T = {α,β})
  (hn : sectorNeighbors G s e v = {i}) (w : V → ℝ) (hw : w v = 0)
  (f : ↥(pinned G L s σ) → ℝ)
  (g : ↥(pinned (G.deleteIncidenceSet v) L (s.erase v) (Function.update σ v c)) → ℝ)
  (g' : ↥(pinned (G.deleteIncidenceSet v) (pinList L i γ) (s.erase v) (Function.update σ v c)) → ℝ)
  (hf : ∀ p ∈ T.powersetCard 2, ∀ x y, Match G L L s σ T e v c i γ p x y → f x = g y)
  (hf' : ∀ p ∈ T.powersetCard 2, ∀ x y, Match G L (pinList L i γ) s σ T e v c i γ p x y →
    f x = g' y)

local notation "F" => action G L s σ (mass G L s σ w) f
local notation "A" => action H L s₀ σ₀ (mass H L s₀ σ₀ w) g
local notation "A'" => action H J s₀ σ₀ (mass H J s₀ σ₀ w) g'
local notation "δ" => delta G L s σ T e v c i γ w g g'

include hv hc hT hb hg hl hn hw hf hf' in
theorem extension_action (x : P) (y : Y) (hxy : reduce hc x = y) :
    (∑ p ∈ T.powersetCard 2, F p x.val) = (∑ p ∈ T.powersetCard 2, A p y.val) +
      δ {x.val.val v,γ} y := by
  have hne := (mem_filter.mp (show i ∈ sectorNeighbors G s e v by simp [hn])).2.1.ne.symm
  have he := (reduce_eq hc x y).mp hxy
  have hyi := he i hne
  have hx := (live_mem_residual hv x).2
  rw [hl] at hx
  let q : Finset ℕ := {x.val.val v,γ}
  have hq : q ∈ T.powersetCard 2 := by
    have h₁ : x.val.val v ≠ γ := by simp at hx; grind
    rw [mem_powersetCard]
    exact ⟨insert_subset (live_of_key hv x).2 (singleton_subset_iff.mpr (by rw [hT]; simp)),
      by simp [q,h₁]⟩
  have hs (p) (hp : p ∈ T.powersetCard 2) :
      F p x.val = A p y.val + (if q = p then δ q y else 0) := by
    by_cases h : Blocked G L s σ v i p x.val.val
    · obtain ⟨hi,hp'⟩ := (blocked_iff hv hn hT hb hg hl hp x).mp h
      have hy : y ∈ E := (mem_doubles ..).mpr (hyi.symm.trans hi)
      let z := (Z).symm ⟨y,hy⟩
      have hm : R' p x.val z.val := ⟨mem_sector.mp x.property,mem_sector.mp z.property,
        he,Or.inr ⟨Or.inl h,rfl⟩⟩
      have hq' : q = p := hp'.symm
      rw [pair_action hv hn hp w hw f g' (hf' p hp) hm,if_pos hq',hq',delta,dif_pos hy]
      change A' p z.val = A p y.val + (A' p z.val - A p y.val)
      ring
    · have hm : R p x.val y.val := ⟨mem_sector.mp x.property,mem_sector.mp y.property,
        he,Or.inl ⟨h,rfl⟩⟩
      rw [pair_action hv hn hp w hw f g (hf p hp) hm]
      by_cases hqp : q = p
      · have hy : y ∉ E := fun hy => h ((blocked_iff hv hn hT hb hg hl hp x).mpr
          ⟨hyi.trans ((mem_doubles ..).mp hy),hqp.symm⟩)
        simp [delta,hy]
      · simp [hqp]
  rw [sum_congr rfl hs,sum_add_distrib]
  simp only [sum_ite_eq,if_pos hq]
  rfl

include hv hc hT ha hb hg hl hn hw hf hf' in
theorem pinned_action (hvs : v ∈ s) (y : Y) (hy : y ∈ E) :
    (∑ p ∈ T.powersetCard 2, A' p ((Z).symm ⟨y,hy⟩).val) = (∑ p ∈ T.powersetCard 2, A p y.val) +
      δ {α,γ} y + δ {β,γ} y := by
  have hvi := (mem_filter.mp (show i ∈ sectorNeighbors G s e v by simp [hn])).2.1.ne.symm
  obtain ⟨x,_,_,he,_,_⟩ := two_extensions hv hvs hc ha hb hg hl hn y hy
  have hxy := (mem_filter.mp (show x ∈ fiber (reduce hc : P → Y) y by rw [he]; simp)).2
  have he' := (reduce_eq hc x y).mp hxy
  have hx : x.val.val i ∉ ({α,β} : Finset ℕ) := by
    rw [he' i hvi,(mem_doubles ..).mp hy]
    simp [Ne.symm hb,Ne.symm hg]
  have hq : ({α,β} : Finset ℕ) ∈ T.powersetCard 2 := by
    rw [mem_powersetCard,hT]
    exact ⟨by intro j hj; simp at *; tauto,by simp [ha]⟩
  let z := (Z).symm ⟨y,hy⟩
  have h₁ : R {α,β} x.val y.val := ⟨mem_sector.mp x.property,mem_sector.mp y.property,he',
    Or.inl ⟨fun h => hx h.2.1,rfl⟩⟩
  have h₂ : R' {α,β} x.val z.val := ⟨mem_sector.mp x.property,mem_sector.mp z.property,he',
    Or.inr ⟨Or.inr hx,rfl⟩⟩
  have heq := (pair_action hv hn hq w hw f g' (hf' _ hq) h₂).symm.trans
    (pair_action hv hn hq w hw f g (hf _ hq) h₁)
  rw [sum_three hT ha hb hg,sum_three hT ha hb hg,heq]
  simp only [delta,dif_pos hy]
  ring

include hv hc hT ha hb hg hl hn hw hf hf' in
theorem energy_action (hvs : v ∈ s) :
    2 * (∑ y : Y, (∑ p ∈ T.powersetCard 2, A p y.val) ^ 2) +
      2 * (∑ y : Y', (∑ p ∈ T.powersetCard 2, A' p y.val) ^ 2) -
      2 * ((∑ y ∈ E, δ {α,γ} y ^ 2) + (∑ y ∈ E, δ {β,γ} y ^ 2)) =
      ∑ j, fiberEnergy (fiber (project G L s σ T e v) j) (localSpare G L s σ T e v)
        (fun x => ∑ p ∈ T.powersetCard 2, F p x.val) := by
  let B₀ := fun y : Y => ∑ p ∈ T.powersetCard 2, A p y.val
  let B₁ := fun y : Y' => ∑ p ∈ T.powersetCard 2, A' p y.val
  let B' := fun y : Y => if hy : y ∈ E then B₁ ((Z).symm ⟨y,hy⟩) else 0
  have he : ∑ y : Y', B₁ y ^ 2 = ∑ y ∈ E, B' y ^ 2 := by
    rw [← sum_coe_sort (E)]
    exact Fintype.sum_equiv (Z) _ _ (fun y => by
      simp only [B',dif_pos (Z y).property,Subtype.coe_eta,Equiv.symm_apply_apply])
  have hr : localSpare G L s σ T e v = 1 := by
    rw [localSpare_live hv,hl,hn]
    norm_num [ha]
  rw [he,hr,← sum_add_distrib]
  refine fiber_energy_eq (reduce hc : P → Y) (E) (fun x => ∑ p ∈ T.powersetCard 2, F p x.val)
    B₀ B' (δ {α,γ}) (δ {β,γ}) (project G L s σ T e v) (fun j => project_surjective j)
    ?_ ?_ ?_
  · intro x y
    rw [project_eq,reduce_eq]
    exact forall_congr' fun j => forall_congr' fun hj => by
      rw [reduce_val,Function.update_of_ne hj]
  · intro y hy
    refine ⟨by rw [card_reduce hv hvs hc hT ha hb hg hl hn,if_neg hy],fun x hx => ?_⟩
    rw [extension_action hv hc hT hb hg hl hn w hw f g g' hf hf' x y (mem_filter.mp hx).2]
    simp [B₀,delta,hy]
  · intro y hy
    obtain ⟨x,z,hxz,hh,hx,hz⟩ := two_extensions hv hvs hc ha hb hg hl hn y hy
    have h₁ : reduce hc x = y := (mem_filter.mp (show x ∈ fiber (reduce hc : P → Y) y
      by rw [hh]; simp)).2
    have h₂ : reduce hc z = y := (mem_filter.mp (show z ∈ fiber (reduce hc : P → Y) y
      by rw [hh]; simp)).2
    refine ⟨x,z,hxz,hh,?_,?_,?_⟩
    · rw [extension_action hv hc hT hb hg hl hn w hw f g g' hf hf' x y h₁,hx]
    · rw [extension_action hv hc hT hb hg hl hn w hw f g g' hf hf' z y h₂,hz]
    · rw [show B' y = B₁ ((Z).symm ⟨y,hy⟩) from dif_pos hy]
      exact pinned_action hv hc hT ha hb hg hl hn w hw f g g' hf hf' hvs y hy

end
end Endpoint.Palette.TwoLeaf
