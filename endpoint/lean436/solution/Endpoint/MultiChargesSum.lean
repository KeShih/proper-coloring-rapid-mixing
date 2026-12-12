import Endpoint.MultiChargesJoin
import Endpoint.MultiChargesOutside
import Endpoint.DoubleSum

/-! # Spare-weighted costs under deletion and contraction -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {v : V} {x y : {i : V // i ≠ v}} {L : V → Finset ℕ}
  {T p : Finset ℕ} {w : V → ℝ}

local notation "X" => {s // s ∈ Ω (support M) L}
local notation "Y" => {i : V // i ≠ v}
local notation "J" => (L ∘ Subtype.val)
local notation "N" => (delete M v)
local notation "r" => (w ∘ Subtype.val)
local notation "U" => {u // u ∈ Ω (support (delete M v)) J}
local notation "Z" => {i : Y // i ≠ y}

local notation "π" => (offCenter (M := M) (L := L) v)

theorem TwoNeighbors.charge_adj_eq (hn : M.TwoNeighbors v x y)
    (hxy : (N).support.Adj x y) (σ : V → ℕ) (τ : Y → ℕ)
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
    (hw : w v = 0) (hr : Palette.Generic (fun i : Y => w i.val))
    (g : (Y → ℕ) → ℝ) :
    M.penalty L σ w (fun s => g (π s).val) =
      (N).penalty J τ r (fun u => g u.val) -
      ∑ p ∈ T.powersetCard 2, ((N).winCharge J τ r p x y (fun u => g u.val) +
        (N).winCharge J τ r p y x (fun u => g u.val)) := by
  have hJ : ∀ i : Y, J i ⊆ T := fun i => hL i.val
  rw [penalty_sum _ _ _ _ _ hL, penalty_sum _ _ _ _ _ hJ, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpT,hp⟩ := mem_powersetCard.mp hp
  rw [← sum_debit]
  exact hn.sum_adj hT hL hv hp hxy _ _
    (fun s h => congrArg (fun z => z * g (π s).val)
      (hn.charge_delete σ τ hT hL hv hp hpT hw hr g s h))

theorem TwoNeighbors.charge_adj (hn : M.TwoNeighbors v x y)
    (hxy : (N).support.Adj x y) (σ : V → ℕ) (τ : Y → ℕ)
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
    (hw : w v = 0) (hr : Palette.Generic (fun i : Y => w i.val))
    (g : (Y → ℕ) → ℝ) :
    M.penalty L σ w (fun s => g (π s).val) ≤
      (N).penalty J τ r (fun u => g u.val) -
      ∑ p ∈ T.powersetCard 2, ((N).winCharge J τ r p x y (fun u => g u.val) +
        (N).winCharge J τ r p y x (fun u => g u.val)) :=
  (hn.charge_adj_eq hxy σ τ hT hL hv hw hr g).le

variable (hn : M.TwoNeighbors v x y) (hxy : ¬ (delete M v).support.Adj x y)

local notation "C" => (contract (delete M v) hn.ne hxy)
local notation "K" => (contractList hn.ne (L ∘ Subtype.val))
local notation "a" => (contractMass hn.ne (w ∘ Subtype.val))
local notation "z" => (Subtype.mk x hn.ne : Z)
local notation "q" => ((card ((L (Subtype.val x) ⊔ L (Subtype.val y))) : ℝ) - 1)
local notation "A" => {t // t ∈ Ω (support C) K}

set_option maxHeartbeats 2000000 in
theorem TwoNeighbors.charge_pair (σ : V → ℕ) (τ : Y → ℕ) (τ' : Z → ℕ)
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
    (hp : p.card = 2) (hpT : p ⊆ T) (hw : w v = 0)
    (hr : Palette.Generic (fun i : Y => w i.val)) (hr' : Palette.Generic a)
    (g : (Y → ℕ) → ℝ) :
    (∑ s, M.spareAction L σ w p (fun t => g (π t).val) s * g (π s).val) =
      (∑ u, (N).debit J τ r p x y (fun t => g t.val) u * g u.val) +
      (∑ t, (C).credit K τ' a p z q (fun u => g (u.val ∘ merge hn.ne)) t *
        g (t.val ∘ merge hn.ne)) := by
  refine hn.sum_match hT hL hv hp hpT hxy _ _ _ ?_ ?_ ?_
  · intro s h
    exact congrArg (fun b => b * g (π s).val) (hn.charge_delete σ τ hT hL hv hp hpT hw hr g s h)
  · intro s t h he
    rw [hn.charge_contract hxy σ τ' hT hv hp hpT hw hr' g s t h.1 h.2.1 he, he]
    rfl
  · intro t ht
    have hx : (contractPull hn.ne hxy J t).val x ∉ p := by
      simpa [contractPull] using ht
    have hy : (contractPull hn.ne hxy J t).val y ∉ p := by
      simpa [contractPull] using ht
    rw [credit_outside _ _ _ _ _ _ _ _ _ ht, debit_outside _ _ _ _ _ _ _ _ _ hx hy]
    exact congrArg (fun b => b * g (t.val ∘ merge hn.ne))
      (contract_outside_clean hn.ne hxy J τ τ' hp r hr' g t ht).symm

theorem TwoNeighbors.charge_eq (σ : V → ℕ) (τ : Y → ℕ) (τ' : Z → ℕ)
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
    (hw : w v = 0) (hr : Palette.Generic (fun i : Y => w i.val))
    (hr' : Palette.Generic a) (g : (Y → ℕ) → ℝ) :
    M.penalty L σ w (fun s => g (π s).val) =
      (N).penalty J τ r (fun u => g u.val) +
        (C).penalty K τ' a (fun t => g (t.val ∘ merge hn.ne)) -
      ∑ p ∈ T.powersetCard 2, ((N).winCharge J τ r p x y (fun u => g u.val) +
        (N).winCharge J τ r p y x (fun u => g u.val) -
        q * (C).winCharge K τ' a p z z (fun t => g (t.val ∘ merge hn.ne))) := by
  have hJ : ∀ i : Y, J i ⊆ T := fun i => hL i.val
  have hK : ∀ i : Z, K i ⊆ T := by
    intro i
    unfold contractList
    split
    · exact inter_subset_left.trans (hJ x)
    · exact hJ i.val
  rw [penalty_sum _ _ _ _ _ hL, penalty_sum _ _ _ _ _ hJ, penalty_sum _ _ _ _ _ hK,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpT,hp⟩ := mem_powersetCard.mp hp
  rw [hn.charge_pair hxy σ τ τ' hT hL hv hp hpT hw hr hr' g, sum_debit, sum_credit]
  exact (show ∀ b c d e : ℝ, b - c + (d + e) = b + d - (c - e) from
    fun _ _ _ _ => by ring) _ _ _ _

theorem TwoNeighbors.charge_upper (σ : V → ℕ) (τ : Y → ℕ) (τ' : Z → ℕ)
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
    (hw : w v = 0) (hr : Palette.Generic (fun i : Y => w i.val))
    (hr' : Palette.Generic a) (g : (Y → ℕ) → ℝ) :
    M.penalty L σ w (fun s => g (π s).val) ≤
      (N).penalty J τ r (fun u => g u.val) +
        (C).penalty K τ' a (fun t => g (t.val ∘ merge hn.ne)) -
      ∑ p ∈ T.powersetCard 2, ((N).winCharge J τ r p x y (fun u => g u.val) +
        (N).winCharge J τ r p y x (fun u => g u.val) -
        2 * (C).winCharge K τ' a p z z (fun t => g (t.val ∘ merge hn.ne))) := by
  have hs : L x.val ∪ L y.val ⊆ T := union_subset (hL x.val) (hL y.val)
  have hc : ((L x.val ∪ L y.val).card : ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card hs).trans_eq hT
  have hq : q ≤ 2 := by linarith
  rw [hn.charge_eq hxy σ τ τ' hT hL hv hw hr hr' g]
  apply sub_le_sub_left
  refine sum_le_sum fun p _ => sub_le_sub_left ?_ _
  exact mul_le_mul_of_nonneg_right hq (sum_nonneg fun _ _ => sq_nonneg _)

end
end Endpoint.Multi
