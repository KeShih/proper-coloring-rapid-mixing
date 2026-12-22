import Endpoint.MultiTwoLeafPinAction
import Endpoint.MultiTwoLeafPinRows

/-! # Cost of the change in a multigraph pair current under pinning -/

open Finset ColoringFiveQuarters Endpoint.Forest
open Endpoint.Palette.LeafEnergy
open Endpoint.Palette.TwoLeaf (pinList)
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
  (i : V) (γ : ℕ) {p : Finset ℕ}

local notation "K" => M.Mode L σ
local notation "J" => (pinList L i γ)
local notation "X" => {z // z ∈ Ω M.support L}
local notation "Y" => {z // z ∈ Ω M.support J}

omit [Fintype V] in
private lemma kept_factor (w : V → ℝ) {A : Finset (Finset V)} (ha : A.Nonempty)
    (hi : i ∉ chooseMin w A) : factor w (kept i A) = factor w A := by
  have hm : chooseMin w A ∈ kept i A := mem_filter.mpr ⟨(choose_spec w ha).1,hi⟩
  obtain ⟨hb,hb'⟩ := choose_spec w (show (kept i A).Nonempty from ⟨_,hm⟩)
  exact congrArg Inv.inv (le_antisymm (hb' _ hm) ((choose_spec w ha).2 _ (mem_filter.mp hb).1))

private lemma kept_le (w : V → ℝ) (hw : ∀ j, 0 < w j) (k : K) :
    0 ≤ factor w (kept i (M.trees L σ k)) ∧
      factor w (kept i (M.trees L σ k)) ≤ factor w (M.trees L σ k) := by
  have hpos (d) (hd : d ∈ M.trees L σ k) : 0 < ∑ j ∈ d, w j :=
    sum_pos (fun j _ => hw j) (M.mark_nonempty L σ k hd)
  obtain ⟨hm,hmin⟩ := choose_spec w (M.trees_nonempty L σ k)
  rcases (kept i (M.trees L σ k)).eq_empty_or_nonempty with he | he
  · rw [he, show factor w ∅ = 0 by simp [factor,chooseMin]]
    exact ⟨le_rfl, (inv_pos.mpr (hpos _ hm)).le⟩
  obtain ⟨hd,_⟩ := choose_spec w he
  have hd' := (mem_filter.mp hd).1
  exact ⟨(inv_pos.mpr (hpos _ hd')).le, inv_anti₀ (hpos _ hm) (hmin _ hd')⟩

private def discrepancy (w : V → ℝ) (f : X → ℝ) (k : K) : ℝ :=
  coeff (M.rows L σ) f k *
    (factor w (kept i (M.trees L σ k)) - factor w (M.trees L σ k))

private theorem pin_expansion (hp : p.card = 2) (w : V → ℝ)
    (f : X → ℝ) (g : Y → ℝ) (hf : ∀ y, f (M.unpin L i γ y) = g y) (y : Y) :
    M.doubleAction J σ w p g y - M.doubleAction L σ w p f (M.unpin L i γ y) =
      ∑ k ∈ M.pairRows L σ p with i ∈ chooseMin w (M.trees L σ k),
        M.rows L σ k (M.unpin L i γ y) * M.discrepancy L σ i w f k := by
  rw [M.pin_action L σ i γ hp w f g hf y, ← mix_doubleAction]
  unfold mix
  rw [← sum_sub_distrib]
  trans ∑ k ∈ M.pairRows L σ p,
    M.rows L σ k (M.unpin L i γ y) * M.discrepancy L σ i w f k
  · exact sum_congr rfl fun k _ => by simp only [discrepancy,mul_sub]
  symm
  refine sum_subset (filter_subset _ _) fun k hk hnot => ?_
  have hi : i ∉ chooseMin w (M.trees L σ k) := fun h => hnot (mem_filter.mpr ⟨hk,h⟩)
  simp [discrepancy, kept_factor i w (M.trees_nonempty L σ k) hi]

/-- On the pin to one color of a pair, the squared change of the pair
current costs at most half the current assigned to this vertex. -/
theorem delta_bound (hp : p.card = 2) (hγ : γ ∈ p) (w : V → ℝ)
    (hw : ∀ j, 0 < w j)
    (f : X → ℝ) (g : Y → ℝ) (hfg : ∀ y, f (M.unpin L i γ y) = g y) :
    2 * (∑ y : Y, (M.doubleAction J σ w p g y -
      M.doubleAction L σ w p f (M.unpin L i γ y)) ^ 2) ≤
    ∑ k ∈ M.pairRows L σ p with i ∈ chooseMin w (M.trees L σ k),
      (slow (M.rows L σ) (M.weight L σ w) f k)^2 := by
  let P := (M.pairRows L σ p).filter fun k => i ∈ chooseMin w (M.trees L σ k)
  let a := M.discrepancy L σ i w f
  simp_rw [M.pin_expansion L σ i γ hp w f g hfg]
  rw [M.sum_unpin L i γ (fun x => (∑ k ∈ P, M.rows L σ k x * a k)^2)]
  rw [pin_norm P a hγ (fun k hk => (mem_filter.mp (mem_filter.mp hk).1).2)
    (fun k hk => ⟨_,(choose_spec w (M.trees_nonempty L σ k)).1, (mem_filter.mp hk).2⟩)]
  refine sum_le_sum fun k _ => ?_
  obtain ⟨hlo,hhi⟩ := M.kept_le L σ i w hw k
  unfold a discrepancy slow
  rw [div_eq_mul_inv, ← multi_factor, mul_pow, mul_pow, sub_sq_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sub_nonneg.mpr hhi) (sub_le_self _ hlo) 2) (sq_nonneg _)

end

end Endpoint.Multi
