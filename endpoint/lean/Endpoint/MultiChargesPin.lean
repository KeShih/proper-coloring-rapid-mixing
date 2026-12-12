import Endpoint.MultiChargesParallel
import Endpoint.MultiChargesOutside
import Endpoint.DoubleSum

/-! # Summing the spare-weighted charge for a pair of parallel edges -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V]
  {M : Multi V} {v : V} {x : {i : V // i ≠ v}} {L : V → Finset ℕ}
  {T p : Finset ℕ} {w : V → ℝ}

local notation "Y" => {i : V // i ≠ v}
local notation "J" => (L ∘ Subtype.val)
local notation "N" => (delete M v)
local notation "r" => (w ∘ Subtype.val)
local notation "X" => {s // s ∈ Ω (support M) L}
local notation "U" => {s // s ∈ Ω (support N) J}
local notation "π" => (offCenter (M := M) (L := L) v)
local notation "K" a => Function.update J x (singleton a : Finset ℕ)

private theorem charge_pair (hn : M.ParallelNeighbor v x)
    (σ : V → ℕ) (τ : Y → ℕ)
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
    (hr : Palette.Generic (fun i : Y => w i.val)) (g : (Y → ℕ) → ℝ)
    (hp : p.card = 2) (hpT : p ⊆ T) :
    (∑ s : X, M.spareAction L σ w p (fun t => g (π t).val) s * g (π s).val) =
      (∑ u : U, (N).debit J τ r p x x (fun t => g t.val) u * g u.val) +
      ∑ a : ↥(J x), ∑ t, (N).spareAction (K a.val) τ r p (fun z => g z.val) t * g t.val := by
  let F := fun s : X => M.spareAction L σ w p (fun t => g (π t).val) s * g (π s).val
  let G := fun u : U => (N).debit J τ r p x x (fun t => g t.val) u * g u.val
  let P := fun t : (N).Pinned J x =>
    (N).spareAction (K t.1.val) τ r p (fun z => g z.val) t.2 * g t.2.val
  suffices h : (∑ s, F s) = (∑ u, G u) + ∑ t, P t by
    rw [Fintype.sum_sigma] at h
    exact h
  refine hn.sum_match hT hL hv hp hpT F G P ?_ ?_ ?_
  · intro s hs
    exact congrArg (· * g (π s).val) (hn.charge_free σ τ hp hr g s hs)
  · rintro s ⟨a, t⟩ hs he
    exact congrArg₂ (· * ·) (hn.charge_pinned σ τ hp hr g s a t hs he)
      (congrArg g (congrArg Subtype.val he))
  · rintro ⟨a, t⟩ ha
    have h : a.val ∉ p := by
      change t.val x ∉ p at ha
      rwa [pin_value (M := N) x J t] at ha
    dsimp only [P, G]
    rw [debit_outside _ _ _ _ _ _ _ _ _ ha ha]
    exact congrArg (· * g t.val) ((N).pin_outside_clean J τ r x g hp a h t)

/-- The two parallel edges cost one copy of the winning charge apiece.
The other summand runs over all possible pins at their common endpoint. -/
theorem ParallelNeighbor.charge_eq (hn : M.ParallelNeighbor v x)
    (σ : V → ℕ) (τ : Y → ℕ)
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
    (hr : Palette.Generic (fun i : Y => w i.val)) (g : (Y → ℕ) → ℝ) :
    M.penalty L σ w (fun s => g (π s).val) =
      (N).penalty J τ r (fun u => g u.val) +
      (∑ a : ↥(J x), (N).penalty (K a.val) τ r (fun t => g t.val)) -
      ∑ p ∈ T.powersetCard 2,
        ((N).winCharge J τ r p x x (fun u => g u.val) +
          (N).winCharge J τ r p x x (fun u => g u.val)) := by
  have hJ (i : Y) : J i ⊆ T := hL i.val
  have hK (a : ↥(J x)) (i : Y) : (K a.val) i ⊆ T := by
    by_cases hi : i = x
    · subst i
      rw [Function.update_self]
      exact singleton_subset_iff.mpr (hJ x a.property)
    · rw [Function.update_of_ne hi]
      exact hJ i
  rw [M.penalty_sum L σ w _ hL, (N).penalty_sum J τ r _ hJ,
    sum_congr rfl (fun a _ => (N).penalty_sum (K a.val) τ r (fun t => g t.val) (hK a)),
    sum_comm (s := univ) (t := T.powersetCard 2), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpT, hpc⟩ := mem_powersetCard.mp hp
  rw [charge_pair hn σ τ hT hL hv hr g hpc hpT, sum_debit, sub_add_eq_add_sub]

theorem ParallelNeighbor.charge_upper (hn : M.ParallelNeighbor v x)
    (σ : V → ℕ) (τ : Y → ℕ)
    (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
    (_hw : w v = 0) (hr : Palette.Generic (fun i : Y => w i.val)) (g : (Y → ℕ) → ℝ) :
    M.penalty L σ w (fun s => g (π s).val) ≤
      (N).penalty J τ r (fun u => g u.val) +
      (∑ a : ↥(J x), (N).penalty (K a.val) τ r (fun t => g t.val)) -
      ∑ p ∈ T.powersetCard 2,
        ((N).winCharge J τ r p x x (fun u => g u.val) +
          (N).winCharge J τ r p x x (fun u => g u.val)) :=
  (hn.charge_eq σ τ hT hL hv hr g).le

end Endpoint.Multi
