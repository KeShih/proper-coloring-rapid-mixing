import Endpoint.SectorInductCore
import Endpoint.LeafEnergyTransfer
import Endpoint.TwoLeafOperator
import Endpoint.TwoLeafCharge
import Endpoint.TwoLeafPin

/-! # Deletion energy at a leaf with two available colors -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.LeafEnergy Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.TwoLeaf

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ}
  {v i : V} {α β γ c : ℕ}

local notation "H" => G.deleteIncidenceSet v
local notation "s₀" => (s.erase v)
local notation "σ₀" => (Function.update σ v c)
local notation "e₀" => (Function.update e v (some c))
local notation "J" => (pinList L i γ)
local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "K" => {k // k ∈ modes G L s σ T e}
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "S₀" => {x // x ∈ pinned H L s₀ σ₀}
local notation "S₁" => {x // x ∈ pinned H J s₀ σ₀}

private theorem action_bound (w : V → ℝ)
    (h : SectorBound G L s σ T e (localSpare G L s σ T e) w) (f : S → ℝ) :
    let d := fun k : K => chooseMin w (Walsh.trees (B G L s σ) k.val)
    cost (fun k => ∑ i ∈ d k, localSpare G L s σ T e i)
      (slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i) (fun x => f x.val)) ≤
      2 * ∑ x : P, (∑ p ∈ T.powersetCard 2, action G L s σ (mass G L s σ w) f p x.val)^2 := by
  intro d
  have hd : Wins (fun k => Walsh.trees (B G L s σ) k.val) (fun D => ∑ i ∈ D, w i) d :=
    fun k => choose_spec w (Walsh.trees_nonempty (B G L s σ) k.val)
  have hb := h d hd (fun x => f x.val)
  simp_rw [Isolated.split_total w d hd f] at hb
  exact hb

private theorem transfer (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β}) (hn : sectorNeighbors G s e v = {i})
    (w : V → ℝ) (hw : w v = 0) (hp : ∀ j, j ≠ v → 0 < w j)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V)
    (hd : Wins (fun k => Walsh.trees (B G L s σ) k.val) (fun D => ∑ i ∈ D, w i) d)
    (hchild : ∀ L' : V → Finset ℕ,
      SectorBound H L' s₀ σ₀ T e₀ (localSpare H L' s₀ σ₀ T e₀) w)
    (F : (V → ℕ) → ℝ) (hF : ∀ x y, (∀ j, j ≠ v → x j = y j) → F x = F y) :
    let a := slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i) (fun x => F x.val.val)
    cost (fun k => ∑ i ∈ d k, localSpare G L s σ T e i) a ≤
      ∑ j, fiberEnergy (fiber (project G L s σ T e v) j) (localSpare G L s σ T e v)
        (total (psi G L s σ T e) a) := by
  intro a
  let f := fun x : S => F x.val
  let g := fun x : S₀ => F x.val
  let g' := fun x : S₁ => F x.val
  have hm (L' : V → Finset ℕ) :
      ∀ p ∈ T.powersetCard 2, ∀ x y, Match G L L' s σ T e v c i γ p x y →
        f x = F y.val := by
    intro p _ x y h
    exact hF _ _ h.2.2.1
  have hf := hm L
  have hf' := hm J
  have hq := charge_transfer hv hvs hc hT ha hb hg hl hn w hw hu d hd f g g' hf hf'
  have h₀ := action_bound w (hchild L) g
  have h₁ := action_bound w (hchild J) g'
  have hαγ : ({α,γ} : Finset ℕ) ∈ T.powersetCard 2 := by
    simp [mem_powersetCard,hT,hb]
  have hβγ : ({β,γ} : Finset ℕ) ∈ T.powersetCard 2 := by
    simp [mem_powersetCard,hT,hg]
  have hα := delta_bound (G := G) (e := e) (i := i) (γ := γ) hαγ (by simp)
    w hp g g' (fun _ => rfl)
  have hβ := delta_bound (G := G) (e := e) (i := i) (γ := γ) hβγ (by simp)
    w hp g g' (fun _ => rfl)
  have he := energy_action hv hc hT ha hb hg hl hn w hw f g g' hf hf' hvs
  have heq : total (psi G L s σ T e) a =
      fun x => ∑ p ∈ T.powersetCard 2, action G L s σ (mass G L s σ w) f p x.val :=
    funext (Isolated.split_total w d hd f)
  rw [heq,← he,mul_add (2 : ℝ)]
  exact hq.trans (sub_le_sub (add_le_add h₀ h₁) (add_le_add hα hβ))

/-- Apply the induction hypothesis to the ordinary deletion and to the same
deletion with the neighbor pinned to the third color. -/
theorem energyAt (hT : T.card = 3) (hne : (sector G L s σ T e).Nonempty)
    (ih : SmallerSectors.{u} s.card) (hv : e v = none)
    (hn : sectorNeighbors G s e v = {i}) (hl : (residual G L s σ v ∩ T).card = 2) :
    EnergyAt G L s σ T e v := by
  obtain ⟨α,β,ha,hL⟩ := card_eq_two.mp hl
  have hsub : ({α,β} : Finset ℕ) ⊆ T := by rw [← hL]; exact inter_subset_right
  have hrem : (T \ {α,β}).card = 1 := by rw [card_sdiff_of_subset hsub,hT]; simp [ha]
  obtain ⟨γ,hγ⟩ := card_eq_one.mp hrem
  have hmiss := (mem_sdiff.mp (show γ ∈ T \ {α,β} by rw [hγ]; simp)).2
  have hb : α ≠ γ := fun h => hmiss (by simp [h])
  have hg : β ≠ γ := fun h => hmiss (by simp [h])
  have htriple : T = {α,β,γ} := by
    rw [← union_sdiff_of_subset hsub,hγ]
    ext j
    simp
  obtain ⟨x,hx⟩ := hne
  have hvs := (live_of_key hv (⟨x,hx⟩ : P)).1
  let b := x.val v
  have hmem : b ∈ L v := ((mem_Ω_iff ..).mp (mem_filter.mp x.property).1).1 v
  intro w hw hp hu d hd u
  have hchild (L' : V → Finset ℕ) := child_bound
    (ih V H L' s₀ (Function.update σ v b) T (Function.update e v (some b))
      (card_erase_lt_of_mem hvs) hT) w hw hp hu
  let F (z : V → ℕ) := if hz : Function.update z v 0 ∈ deleted G L s σ T e v then
    u ⟨_,hz⟩ else 0
  have hF (x y : V → ℕ) (h : ∀ j, j ≠ v → x j = y j) : F x = F y := by
    have he : Function.update x v 0 = Function.update y v 0 := by
      funext j
      by_cases hj : j = v <;> simp [hj,h]
    simp only [F,he]
  have heq : (fun z : P => F z.val.val) = u ∘ project G L s σ T e v := by
    funext z
    have hz : Function.update z.val.val v 0 ∈ deleted G L s σ T e v :=
      (project G L s σ T e v z).property
    simp only [F,dif_pos hz]
    rfl
  have h := transfer hv hvs hmem htriple ha hb hg hL hn w hw hp hu d hd hchild F hF
  rw [heq] at h
  exact h

end

end Endpoint.Palette.TwoLeaf
