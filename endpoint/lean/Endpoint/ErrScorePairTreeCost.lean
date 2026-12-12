import Endpoint.ErrScorePairTreeSum
import Endpoint.ScoreDiff

/-! # Averaging the tree cost of restricted comparisons -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section
namespace Endpoint.ScoreDiff.Moves

open Masks

variable {X T Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]
  (M : Moves X T) (p : W → ℝ) (d : W → X → Y → ℝ) (v ℓ : Y → ℝ)
  {q C : ℝ}

theorem cost_div (g : X → ℝ) (q : ℝ) :
    M.cost (fun x => g x / q) = (1 / q ^ 2) * M.cost g := by
  unfold cost
  rw [← edges_mul]
  apply congrArg M.edges
  funext x z k
  rw [← sub_div,div_pow]
  ring

theorem pair_cost (hr : M.Reversible) (hℓ : ∀ z, 0 < ℓ z) (hC : 0 ≤ C)
    (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w ≤ 1)
    (hvar : ∀ w, p w ≠ 0 → ∀ x t, t ∈ M.trees x →
      ∑ y, ℓ y * |d w (M.flip x t) y - d w x y| ≤ C * M.k x t)
    (hlost : ∀ w, p w ≠ 0 → ∀ x y, ∑ t ∈ M.trees x, max (d w x y - d w (M.flip x t) y) 0 ≤
      ℓ y * q * d w x y) :
    M.cost (fun x => avg p (fun w => avg (d w x) v / q)) ≤
    2 * C * M.law.mean (fun x => avg p (fun w => (squareMass (d w) v x) / q)) := by
  let g := fun w x => avg (d w x) v / q
  have hn : 0 ≤ avg p (fun w => M.cost (g w)) :=
    sum_nonneg fun w _ => mul_nonneg (hp w) (sum_nonneg fun x _ =>
      mul_nonneg (M.law.nonneg x) (sum_nonneg fun t _ =>
        div_nonneg (sq_nonneg _) (M.nonneg x t)))
  refine (M.cost_avg p hp g).trans ((mul_le_of_le_one_left hn hs).trans ?_)
  change _ ≤ 2 * C * avg M.law.prob (fun x => avg p (fun w => squareMass (d w) v x / q))
  rw [avg_swap M.law.prob p (fun x w => squareMass (d w) v x / q)]
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm (2 * C)]
  by_cases hw : p w = 0
  · simp only [hw,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ (hp w)
  have h := M.raw_cost (d w) v ℓ hℓ hr hC (hvar w hw) (hlost w hw)
  dsimp only [g]
  rw [M.cost_div (fun x => avg (d w x) v) q, show (∑ x, M.law.prob x * (squareMass (d w) v x / q)) =
      M.law.mean (squareMass (d w) v) / q by simp only [Insertion.Law.mean, sum_div, mul_div_assoc]]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / q ^ 2)).trans_eq ?_
  by_cases hq : q = 0
  · simp [hq]
  · field_simp

end Endpoint.ScoreDiff.Moves

namespace Endpoint.JointReport.Draw
open ReportLaw Masks ScoreDiff

variable {V C W X T : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype W] [Fintype X] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : X → V → Option C) (r : Finset V) (z : Index V C)
  (e ℓ : Index V C → ℝ) (M : Moves X T)

theorem pair_tree_cost (a : X) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (h : ∀ i v, (tests z v).check (x i v) = true)
    {L : ℝ} (hr : M.Reversible) (hℓ : ∀ u, 0 < ℓ u) (hL : 0 ≤ L)
    (he : ∀ w, D.μ w ≠ 0 → D.U (x a) r w 0 z ≠ 0 →
      let d := fun i => D.U (x i) r w 1
      (∀ i y, 0 ≤ d i y) ∧
      (∀ i t, t ∈ M.trees i → ∑ y, ℓ y * |d (M.flip i t) y - d i y| ≤ L * M.k i t) ∧
      ∀ i y, ∑ t ∈ M.trees i, max (d i y - d (M.flip i t) y) 0 ≤
        ℓ y * Fintype.card C * d i y) :
    M.cost (fun i => D.pairH (x i) r e z) ≤ 2 * L * M.law.mean (fun i => D.pairPrice (x i) r e z) := by
  let p := fun w => D.μ w * (D.U (x a) r w 0 z / mass s (x a) z)
  let d := fun w i => D.U (x i) r w 1
  let v := fun y => e y - e z
  have hrat (i : X) (w : W) :
      D.U (x i) r w 0 z / mass s (x i) z = D.U (x a) r w 0 z / mass s (x a) z :=
    (Thinning.restricted_ratios s ρ _ r (D.R w 0) z (h i)).1.trans
      (Thinning.restricted_ratios s ρ _ r (D.R w 0) z (h a)).1.symm
  have hp (w : W) : 0 ≤ p w := by
    have hm := Thinning.restricted_bounds s ρ (x a) r hρ hρ'.le z
    exact mul_nonneg (D.nonneg w) (div_nonneg (D.U_nonneg (x a) r hρ hρ' w 0 z)
      (hm.1.trans hm.2))
  have hs : ∑ w, p w ≤ 1 := (D.ratio_avg (x a) r 0 z).trans_le
    (ratio_bounds (x a) r hρ hρ' z).2
  have hu (w : W) (hw : p w ≠ 0) := he w (left_ne_zero_of_mul hw)
    (fun hzero => right_ne_zero_of_mul hw (div_eq_zero_iff.mpr (.inl hzero)))
  have hv (i : X) : D.pairH (x i) r e z =
      avg p (fun w => avg (d w i) v / Fintype.card C) := by
    refine sum_congr rfl fun w _ => ?_
    dsimp only [p,d,v]
    rw [hrat i w,mul_assoc]
    congr 2
    simp only [avg,sum_div, div_mul_eq_mul_div]
  simp_rw [hv]
  refine (M.pair_cost p d v ℓ hr hℓ hL hp hs (fun w hw => (hu w hw).2.1)
    (fun w hw => (hu w hw).2.2)).trans_eq ?_
  simp only [pairPrice,hrat,p,d,v,Moves.squareMass]

end Endpoint.JointReport.Draw
end
