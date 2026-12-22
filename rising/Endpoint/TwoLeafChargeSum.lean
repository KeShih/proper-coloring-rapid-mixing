import Endpoint.TwoLeafChargeDef
import Endpoint.LeafEnergyTransfer

/-! # Exact loss at the winning tree for a binary leaf -/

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

def hit (i : V) (w : V → ℝ) (A : Finset (Finset V)) : ℝ :=
  if i ∈ chooseMin w A then (factor w A) ^ 2 else 0

def net (i : V) (γ : ℕ) (p : Finset ℕ) (w r : V → ℝ) (A : Finset (Finset V)) : ℝ :=
  ((∑ j ∈ chooseMin w A, r j) - if γ ∈ p ∧ i ∈ chooseMin w A then 1 else 0) *
    (factor w A) ^ 2

theorem hit_sum (i : V) (w : V → ℝ) (f : S → ℝ) {p : Finset ℕ} (hp : p ⊆ T) :
    (∑ x : P, mix (Walsh.rows W) (pairRows G L s σ p) (Walsh.trees W) (hit i w) f x.val *
      f x.val) = assigned G L s σ T e i p w f := by
  unfold mix
  simp only [sum_mul]
  rw [sum_comm]
  let F := (modes G L s σ T e).filter fun k => pair k = p
  have hF : F ⊆ pairRows G L s σ p := fun k hk =>
    mem_filter.mpr ⟨mem_univ k,(mem_filter.mp hk).2⟩
  rw [← sum_subset hF]
  · unfold assigned
    rw [show ((modes G L s σ T e).filter fun k =>
      pair k = p ∧ i ∈ chooseMin w (Walsh.trees W k)) =
        F.filter (fun k => i ∈ chooseMin w (Walsh.trees W k)) by
        ext k; simp [F,and_assoc]]
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hm : k ∈ modes G L s σ T e := (mem_filter.mp hk).1
    have he := restrict_coeff G L s σ T e f ⟨k,hm⟩
    change ∑ x : P, Walsh.rows W k x.val * f x.val = coeff (Walsh.rows W) f k at he
    simp_rw [mul_right_comm (Walsh.rows W k _)
      (coeff (Walsh.rows W) f k * hit i w (Walsh.trees W k))]
    rw [← sum_mul,he]
    by_cases hi : i ∈ chooseMin w (Walsh.trees W k)
    · rw [hit,if_pos hi,if_pos hi,slow,div_eq_mul_inv,← tree_factor w k]
      ring
    · simp [hi,hit]
  · intro k hk hn
    have hpk := (mem_filter.mp hk).2
    refine sum_eq_zero fun x _ => ?_
    have hz : Walsh.rows W k x.val = 0 := by
      by_contra h
      have hpt : pair k ⊆ T := hpk.symm ▸ hp
      exact hn (mem_filter.mpr ⟨mem_modes.mpr
        ⟨hpt,(row_key hpt h).symm.trans (mem_sector.mp x.property)⟩,hpk⟩)
    rw [hz,zero_mul,zero_mul]

theorem sum_net (i : V) (γ : ℕ) (w r : V → ℝ) (f : S → ℝ)
    {p : Finset ℕ} (hp : p ⊆ T) :
    (∑ x : P, mix (Walsh.rows W) (pairRows G L s σ p) (Walsh.trees W) (net i γ p w r) f x.val *
      f x.val) = (∑ x : P, mix (Walsh.rows W) (pairRows G L s σ p) (Walsh.trees W)
        (clean w r) f x.val * f x.val) - if γ ∈ p then assigned G L s σ T e i p w f else 0 := by
  by_cases hγ : γ ∈ p
  · rw [if_pos hγ, ← hit_sum i w f hp, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sub_mul]
    apply congrArg (· * f x.val)
    unfold mix
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold hit clean net
    by_cases hi : i ∈ chooseMin w (Walsh.trees W k) <;> simp [hi,hγ]
    ring
  · simp [net,hγ,clean,mix]

def debt (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)
    (i : V) (γ : ℕ) (w : V → ℝ) (f : ↥(pinned G L s σ) → ℝ) : ℝ :=
  ∑ p ∈ T.powersetCard 2, if γ ∈ p then assigned G L s σ T e i p w f else 0

theorem debt_nonneg (i : V) (γ : ℕ) (w : V → ℝ) (f : S → ℝ) :
    0 ≤ debt G L s σ T e i γ w f := by
  refine sum_nonneg fun p _ => ?_
  split
  · exact sum_nonneg fun k _ => sq_nonneg _
  · exact le_refl _

theorem debt_pair (hT : T = {α,β,γ}) (ha : α ≠ β) (hb : α ≠ γ) (hg : β ≠ γ)
    (i : V) (w : V → ℝ) (f : S → ℝ) :
    assigned G L s σ T e i {α,γ} w f + assigned G L s σ T e i {β,γ} w f ≤
      debt G L s σ T e i γ w f := by
  let A : Finset (Finset ℕ) := {{α,γ},{β,γ}}
  have hsub : A ⊆ T.powersetCard 2 := by
    intro p hp
    simp only [A,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> rw [mem_powersetCard,hT] <;> simp [hb,hg]
  have hne : ({α,γ} : Finset ℕ) ≠ {β,γ} := by
    intro h
    have hx : α ∈ ({β,γ} : Finset ℕ) := by rw [← h]; simp
    simp [ha,hb] at hx
  unfold debt
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · simp [A, hne]
  · intro p _ _
    split
    · exact sum_nonneg fun k _ => sq_nonneg _
    · exact le_refl _

theorem net_total (i : V) (γ : ℕ) (w r : V → ℝ) (f : S → ℝ) :
    let d := fun k : K => chooseMin w (Walsh.trees W k.val)
    (∑ p ∈ T.powersetCard 2, ∑ x : P, mix (Walsh.rows W) (pairRows G L s σ p) (Walsh.trees W)
      (net i γ p w r) f x.val * f x.val) =
    cost (fun k => ∑ j ∈ d k, r j)
      (slow (psi G L s σ T e) (fun k => ∑ j ∈ d k, w j) (fun z => f z.val)) -
      debt G L s σ T e i γ w f := by
  intro d
  rw [uncharged (T := T) (e := e) r w f]
  simp only [sum_mul]
  conv_rhs => lhs; rw [sum_comm]
  rw [debt, ← sum_sub_distrib]
  exact sum_congr rfl fun p hp => sum_net i γ w r f (mem_powersetCard.mp hp).1

end

end Endpoint.Palette.TwoLeaf
