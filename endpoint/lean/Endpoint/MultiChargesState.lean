import Endpoint.MultiChargesMap
import Endpoint.DoublePull

/-! # Transfer of the spare-weighted action at a coloring -/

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

private theorem debit_swap (σ : V → ℕ)
    (w : V → ℝ) (p : Finset ℕ) (i j : V) (f : X → ℝ) (s : X) :
    M.debit L σ w p i j f s = M.debit L σ w p j i f s := by
  unfold debit
  exact sub_right_comm _ _ _

variable (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)
  (hT : T.card = 3) (hL : ∀ i, L i ⊆ T) (hv : L v = T)
  (hp : p.card = 2) (hpT : p ⊆ T) (hw : w v = 0)
  (hr : Palette.Generic (fun i : {i : V // i ≠ v} => w i.val))
  (g : ({i : V // i ≠ v} → ℕ) → ℝ) (s : ↥(Ω M.support L))

set_option maxHeartbeats 600000 in
include hT hv hp hpT hw hr in
theorem TwoNeighbors.charge_attached (hn : M.TwoNeighbors v x y)
    (hc : s.val v ∈ p) (hx : s.val x.val ∈ p) (hy : s.val y.val ∉ p) :
    M.spareAction L σ w p (fun t => g (offCenter v t).val) s =
      (N).debit J τ r p x y (fun u => g u.val) (offCenter v s) := by
  have hl : p ⊆ L v := hv.symm ▸ hpT
  have ha : LeafMatch M v x p s.val (offCenter v s).val :=
    hn.leafMatch (fun _ => rfl) hc hx hy
  rw [spareAction, leaf_mix M v x L σ τ hp hl (clean w (M.spare L))
    (fun t => g (offCenter v t).val)
    (fun u => g u.val) (fun _ _ e => congrArg g (funext e.color)) ha]
  unfold debit spareAction hitAction mix
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  by_cases hz : (N).rows J τ k (offCenter v s) = 0
  · simp [hz]
  have hn' := (N).trees_nonempty J τ k
  have hyo : (offCenter v s).val y ∉ p := hy
  have hny : y ∉ chooseMin r ((N).trees J τ k) :=
    fun hy' => hyo ((N).win_mem J τ r hk hz hy')
  have hF : ∀ d, (∑ i ∈ leafSet v x d, w i) = ∑ i ∈ d, r i :=
    fun d => mass_leafSet x d hw
  dsimp only [clean]
  rw [image_min_eq _ hF hr hn', factor_image _ hF hn', hn.charge_leaf hv hT hny]
  simp only [hyo, hny, and_false, false_and, if_false, mul_zero, sub_zero]

include hT hL hv hp hpT hw hr in
theorem TwoNeighbors.charge_delete (hn : M.TwoNeighbors v x y)
    (h : ¬ (s.val v ∈ p ∧ s.val x.val ∈ p ∧ s.val y.val ∈ p)) :
    M.spareAction L σ w p (fun t => g (offCenter v t).val) s =
      (N).debit J τ r p x y (fun u => g u.val) (offCenter v s) := by
  have passive_case (ha : Passive M v L J p s.val (offCenter v s).val)
      (he : s.val x.val ∈ p ↔ s.val y.val ∈ p) :
      M.spareAction L σ w p (fun t => g (offCenter v t).val) s =
        (N).debit J τ r p x y (fun u => g u.val) (offCenter v s) := by
    rw [spareAction, passive_mix M v L J σ τ hp (clean w (M.spare L))
      (fun t => g (offCenter v t).val)
      (fun u => g u.val) (fun _ _ e => congrArg g (funext e.color)) ha]
    exact (N).mix_debit J τ r p x y _ _ (includeSet v)
      (fun d => sum_includeSet v d w) hr (hn.charge_common L) he
  by_cases hc : s.val v ∈ p
  · by_cases hx : s.val x.val ∈ p
    · exact hn.charge_attached σ τ hT hv hp hpT hw hr g s hc hx (fun hy => h ⟨hc,hx,hy⟩)
    by_cases hy : s.val y.val ∈ p
    · rw [debit_swap]
      exact hn.symm.charge_attached σ τ hT hv hp hpT hw hr g s hc hy hx
    refine passive_case (passive_isolated (fun _ => rfl) ?_) (iff_of_false hx hy)
    intro j hj
    rcases (hn.adj j).mp hj with hj | hj
    · rw [hj]; exact hx
    · rw [hj]; exact hy
  have hs := (mem_Ω_iff ..).mp s.property
  have he (i : V) (ha : M.support.Adj v i) : s.val i ∈ p := by
    by_contra hi
    have hcard : (T \ p).card ≤ 1 := by rw [card_sdiff_of_subset hpT, hT, hp]
    exact hs.2 _ _ ha (card_le_one.mp hcard _ (mem_sdiff.mpr ⟨hL _ (hs.1 v),hc⟩)
      _ (mem_sdiff.mpr ⟨hL _ (hs.1 i),hi⟩))
  exact passive_case (passive_outside (fun _ => rfl) hc)
    (iff_of_true (he _ ((hn.adj _).mpr (.inl rfl))) (he _ ((hn.adj _).mpr (.inr rfl))))

end
end Endpoint.Multi
