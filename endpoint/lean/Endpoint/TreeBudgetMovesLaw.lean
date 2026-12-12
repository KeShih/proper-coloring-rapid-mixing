import Endpoint.HistoryCovTree
import Endpoint.ScoreDiffMask

/-! # The uniform inversion law for a nonempty child -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Insertion Endpoint.ScoreDiff
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (k : Record S V C (t+1)) (hn : (A.childSpace d j k).Nonempty)

local notation "X" => (A.childSpace d j k)
local notation "K" => (Forest.k (A.orderForest d j t) k (Fin.last t))

def childMoves : Moves ↥X (V → C) where
  law := {
    prob := fun _ => (1 : ℝ) / (X).card
    nonneg := fun _ => by positivity
    total := by
      have h : ((X).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one_div, div_self h] }
  trees x := A.orderTrees d j k x.val
  flip x y := if hy : y ∈ X then ⟨y, hy⟩ else x
  k x y := K x.val y
  nonneg x y := (A.orderForest d j t).k_nonneg _ _ _ _

local notation "M" => (A.childMoves d j k hn)

theorem childMoves_flip (x : ↥X) (y : V → C) (hy : y ∈ (M).trees x) :
    ((M).flip x y).val = y := by
  have hh := ((A.mem_orderTrees d j).mp hy).2.1
  simp only [childMoves, dif_pos hh]

theorem childMoves_mean (f : (V → C) → ℝ) :
    (M).law.mean (fun x => f x.val) = finE X f := by
  simp only [Law.mean, childMoves, finE, ← mul_sum]
  rw [one_div, div_eq_inv_mul]
  exact congrArg (_ * ·) (Finset.sum_attach X f)

theorem childMoves_edges (f : (V → C) → (V → C) → ℝ → ℝ) :
    (M).edges (fun x y r => f x.val y.val r) =
    finE X (fun x => ∑ y ∈ A.orderTrees d j k x, f x y (K x y)) := by
  rw [← A.childMoves_mean d j k hn]
  unfold Moves.edges Law.mean
  refine sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  exact sum_congr rfl fun y hy => by dsimp only; rw [A.childMoves_flip d j k hn x y hy]; rfl

theorem childTree_cost (H : (V → C) → ℝ) :
    A.childTree d j k H = (M).cost (fun x => H x.val) :=
  (A.childMoves_edges d j k hn (fun x y r => (H y - H x) ^ 2 / r)).symm

private theorem order_k_symm (x y : V → C) : K x y = K y x := by
  have h : changed univ x y = changed univ y x := by ext; simp [changed, ne_comm]
  simp only [Forest.k, orderForest, h]

theorem childMoves_reversible : (M).Reversible := by
  intro f
  let pull (x : V → C) : ↥X := if h : x ∈ X then ⟨x,h⟩ else ⟨hn.choose, hn.choose_spec⟩
  have hp (x : ↥X) : pull x.val = x := dif_pos x.property
  let g (x y : V → C) (r : ℝ) := f (pull x) (pull y) r
  have hf : f = fun x y r => g x.val y.val r := by simp only [g, hp]
  rw [hf, A.childMoves_edges d j k hn (fun x y r => g y x r), A.childMoves_edges d j k hn g]
  unfold finE
  congr 1
  simp only [orderTrees, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  simp only [hx, hy, true_and, A.order_k_symm d j k y x,
    show TreeFlip (A.finish d (schedule j k) k.2).graph univ y x ↔
      TreeFlip (A.finish d (schedule j k) k.2).graph univ x y from
      ⟨TreeFlip.symm, TreeFlip.symm⟩]

theorem childMoves_k (x : ↥X) (y : V → C) (_hy : y ∈ (M).trees x) :
    (M).k x y = 0 ∨ 1 ≤ (M).k x y := by
  by_cases hz : (M).k x y = 0
  · exact Or.inl hz
  right
  let c := (A.orderForest d j t).charge k (Fin.last t)
  change (∑ v ∈ changed univ x.val y, c v) ≠ 0 at hz
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hc : c i = 1 := by
    simp only [c, orderForest, charge, credit] at hne ⊢
    split_ifs at hne ⊢ <;> first | contradiction | skip
    split at hne <;> simp_all
  exact hc.ge.trans (single_le_sum (f := c) (fun v _ => (A.orderForest d j t).nonneg _ _ v) hi)

end Endpoint.History.Frame
