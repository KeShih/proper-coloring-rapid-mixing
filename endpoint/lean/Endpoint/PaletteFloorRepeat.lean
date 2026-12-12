import Endpoint.PaletteFloorRepeatCount
import Endpoint.PaletteFloorRedrawPair
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Summing the redraw estimate over island-to-singleton contacts -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Y : I → Finset V} {S S₁ : Finset V} {κ b χ η c C : ℝ}

local notation "L" => (unifList q)
local notation "X" => (Ω G (unifList q))
local notation "R" => (10 * b * χ * q)

theorem redraw_cost (ha : IsAggregator (aggregate G Y S₁ (range q).card κ) c)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hq : 0 < q) (hr : 4 ≤ b * χ * q) (f : (V → ℕ) → ℝ) :
    meanSquare G q f (redrawReturn G q Y S S₁ κ b χ) ≤
      8 * Real.exp 3 * meanSquare G q f (weightedCount G q Y S₁ κ R) +
      8 * finInner X f (Lop G L f) := by
  have hd (v : V) : G.degree v ≤ q := (Nat.le_add_right _ _).trans (hdeg v)
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := Y i) fun l _ =>
      sum_le_sum (s := G.neighborFinset l ∩ S) fun s hs =>
        redraw_pair (b := b) (χ := χ) ha hY hdeg hq hr i
          ((G.mem_neighborFinset ..).mp (mem_inter.mp hs).1) f
  simp only [sum_add_distrib, ← mul_sum, meanSquare_sum] at h
  refine h.trans (add_le_add ?_ ?_)
  · have hw := meanSquare_mono (G := G) (q := q) f (repeat_weight (S := S) ha hd R)
    rw [meanSquare_smul] at hw
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4 * Real.exp 3)).trans_eq (by ring)
  · rw [finInner_Lop_eq_sum_normSq]
    have he := repeat_energy (S := S) hY hd (fun s => finNormSq X (Qv G L s f))
      (fun _ => finNormSq_nonneg _ _)
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8 / (q : ℝ))).trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

theorem redraw_normalized (ha : IsAggregator (aggregate G Y S₁ (range q).card κ) (244 * κ * η))
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hq : 0 < q) (hr : 4 ≤ b * χ * q) (hC : 1318 ≤ C) (f : (V → ℕ) → ℝ) :
    meanSquare G q f (redrawReturn G q Y S S₁ κ b χ) ≤
      C * meanSquare G q f (weightedCount G q Y S₁ κ R) +
      C * finInner X f (Lop G L f) := by
  refine (redraw_cost ha hY hdeg hq hr f).trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ ?_) (mul_le_mul_of_nonneg_right (by linarith) ?_))
  · have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
    rw [← Real.exp_nat_mul] at he
    norm_num at he
    linarith
  · exact finE_nonneg _ fun x _ => mul_nonneg (sq_nonneg _) (weightedCount_nonneg ha R x)
  · rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _

end
end Endpoint.PaletteFloor
