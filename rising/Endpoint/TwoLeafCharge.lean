import Endpoint.TwoLeafChargeSum
import Endpoint.TwoLeafChargeLocal
import Endpoint.TwoLeafProject
import Endpoint.TwoLeafSum

/-! # Transfer of the penalty at a leaf with two available colors -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning Endpoint.Palette.Isolated
open scoped Classical

open Endpoint.Palette.LeafEnergy

namespace Endpoint.Palette.TwoLeaf

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v i : V} {c α β γ : ℕ}

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "K" => {k // k ∈ modes G L s σ T e}
local notation "H" => G.deleteIncidenceSet v
local notation "U" => Function.update σ v c
local notation "E" => Function.update e v (some c)
local notation "R" => localSpare H L (s.erase v) U T E
local notation "Z" => B H L (s.erase v) U
local notation "Q" => {x // x ∈ pinned H L (s.erase v) U}
local notation "Y" => {x // x ∈ child G L s σ T e v c}

variable {L' : V → Finset ℕ}
local notation "Q₁" => {x // x ∈ pinned H L' (s.erase v) U}
local notation "Z₁" => B H L' (s.erase v) U
local notation "R₁" => localSpare H L' (s.erase v) U T E

def parentWeight (w : V → ℝ) (d : K → Finset V) (k : M) : ℝ :=
  if h : k ∈ modes G L s σ T e then
    (∑ i ∈ d ⟨k,h⟩, localSpare G L s σ T e i) * ((∑ i ∈ d ⟨k,h⟩, w i)⁻¹) ^ 2
  else 0

theorem weight_match (hv : e v = none)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β}) (hn : sectorNeighbors G s e v = {i})
    (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    {x : S} {y : Q₁} {p : Finset ℕ} (hp : p ∈ T.powersetCard 2)
    (hxy : Match G L L' s σ T e v c i γ p x y)
    (k : M) (hk : pair k = p) (hx : Walsh.rows W k x ≠ 0) :
    parentWeight w d k = net i γ p w R₁ (Leaf.marks v k) := by
  subst p
  have hpt := (mem_powersetCard.mp hp).1
  have hm : k ∈ modes G L s σ T e :=
    mem_modes.mpr ⟨hpt,(row_key hpt hx).symm.trans hxy.1⟩
  let j : K := ⟨k,hm⟩
  have he : chooseMin w (Leaf.marks v k) = (d j).erase v := selected w hw hu d hd j
  rw [parentWeight, dif_pos hm, net, factor, he, erase_mass _ hw]
  rcases (d j).erase v |>.eq_empty_or_nonempty with hz | hne
  · have hm' : ∑ i ∈ d j, w i = 0 := by rw [← erase_mass w hw,hz,sum_empty]
    simp [j] at hm'
    simp [hm',j]
  · have hγ : γ ∈ T ∧ γ ∉ ({α,β} : Finset ℕ) := by
      simp [hT,Ne.symm hb,Ne.symm hg]
    have H₁ := charge_local hv hn hl ha hγ hT hp (active_at hx (hd j).1) hxy hne
    exact congrArg (· * ((∑ i ∈ d j, w i)⁻¹) ^ 2) H₁

theorem pair_match (hv : e v = none)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β}) (hn : sectorNeighbors G s e v = {i})
    (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (f : S → ℝ) (g : Q₁ → ℝ) {p : Finset ℕ} (hp : p ∈ T.powersetCard 2)
    (hfg : ∀ x y, Match G L L' s σ T e v c i γ p x y → f x = g y)
    {x : S} {y : Q₁} (hxy : Match G L L' s σ T e v c i γ p x y) :
    evalAt (parentWeight w d) p f x * f x =
      mix (Walsh.rows Z₁) (pairRows H L' (s.erase v) U p) (Walsh.trees Z₁)
        (net i γ p w R₁) g y * g y := by
  rw [← transport hv hn hp _ f g hfg hxy,hfg x y hxy]
  apply congrArg (· * g y)
  unfold mix evalAt
  refine sum_congr rfl fun k hk => ?_
  by_cases hx : Walsh.rows W k x = 0
  · simp [hx]
  rw [weight_match hv hT ha hb hg hl hn w hw hu d hd hp hxy k (mem_filter.mp hk).2 hx]

local notation "L₀" => pinList L i γ
local notation "Q'" => {x // x ∈ pinned H L₀ (s.erase v) U}
local notation "Y'" => {x // x ∈ child G L₀ s σ T e v c}
local notation "Z'" => B H L₀ (s.erase v) U
local notation "R'" => localSpare H L₀ (s.erase v) U T E

theorem sum_transfer (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β}) (hn : sectorNeighbors G s e v = {i})
    (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (f : S → ℝ) (g : Q → ℝ) (g' : Q' → ℝ)
    (hfg : ∀ p ∈ T.powersetCard 2, ∀ x y, Match G L L s σ T e v c i γ p x y → f x = g y)
    (hfg' : ∀ p ∈ T.powersetCard 2, ∀ x y, Match G L L₀ s σ T e v c i γ p x y → f x = g' y) :
    cost (fun k => ∑ j ∈ d k, localSpare G L s σ T e j)
        (slow (psi G L s σ T e) (fun k => ∑ j ∈ d k, w j) (fun z => f z.val)) =
      (∑ p ∈ T.powersetCard 2, ∑ x : Y, mix (Walsh.rows Z) (pairRows H L (s.erase v) U p)
        (Walsh.trees Z) (net i γ p w R) g x.val * g x.val) +
      (∑ p ∈ T.powersetCard 2, ∑ x : Y', mix (Walsh.rows Z') (pairRows H L₀ (s.erase v) U p)
        (Walsh.trees Z') (net i γ p w R') g' x.val * g' x.val) := by
  rw [weighted_cost _ _ d f (fun _ => parentWeight w d) (fun _ k _ =>
    by rw [parentWeight,dif_pos k.property])]
  simp only [sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpt,hpc⟩ := mem_powersetCard.mp hp
  apply sum_match hv hvs hc hT ha hb hg hl hn hpt hpc
  · intro x y hxy
    exact pair_match hv hT ha hb hg hl hn w hw hu d hd f g hp (hfg p hp) hxy
  · intro x y hxy
    exact pair_match hv hT ha hb hg hl hn w hw hu d hd f g' hp (hfg' p hp) hxy

/-- The parent penalty is bounded by the two child penalties minus the
winning-current charges at the neighbor on the two pairs involving γ. -/
theorem charge_transfer (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (hl : residual G L s σ v ∩ T = {α,β}) (hn : sectorNeighbors G s e v = {i})
    (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (f : S → ℝ) (g : Q → ℝ) (g' : Q' → ℝ)
    (hfg : ∀ p ∈ T.powersetCard 2, ∀ x y, Match G L L s σ T e v c i γ p x y → f x = g y)
    (hfg' : ∀ p ∈ T.powersetCard 2, ∀ x y, Match G L L₀ s σ T e v c i γ p x y → f x = g' y) :
    let d₀ := fun k : ↥(modes H L (s.erase v) U T E) => chooseMin w (Walsh.trees Z k.val)
    let d₁ := fun k : ↥(modes H L₀ (s.erase v) U T E) => chooseMin w (Walsh.trees Z' k.val)
    cost (fun k => ∑ j ∈ d k, localSpare G L s σ T e j)
        (slow (psi G L s σ T e) (fun k => ∑ j ∈ d k, w j) (fun z => f z.val)) ≤
      cost (fun k => ∑ j ∈ d₀ k, R j)
        (slow (psi H L (s.erase v) U T E) (fun k => ∑ j ∈ d₀ k, w j) (fun z => g z.val)) +
      cost (fun k => ∑ j ∈ d₁ k, R' j)
        (slow (psi H L₀ (s.erase v) U T E) (fun k => ∑ j ∈ d₁ k, w j) (fun z => g' z.val)) -
      (assigned H L (s.erase v) U T E i {α,γ} w g + assigned H L (s.erase v) U T E i {β,γ} w g) := by
  intro d₀ d₁
  rw [sum_transfer hv hvs hc hT ha hb hg hl hn w hw hu d hd f g g' hfg hfg',
    net_total, net_total, sub_add_sub_comm]
  exact sub_le_sub_left ((debt_pair (e := E) hT ha hb hg i w g).trans
    (le_add_of_nonneg_right (debt_nonneg (T := T) (e := E) i γ w g'))) _

end

end Endpoint.Palette.TwoLeaf
