import Endpoint.PaletteFloorIncomingCollisionPair
import Endpoint.PaletteFloorIncomingCollisionCount

/-! # Summing the redraw estimates over all ordered contacts -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Collision

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

local notation "L" => (unifList q : V → Finset ℕ)
local notation "X" => (Ω G L)

variable (v : V) (f m : (V → ℕ) → ℝ) (T : (V → ℕ) → Finset V)

local notation "N" => (G.neighborFinset v)



theorem forward_sum (x : V → ℕ) (hT : T x ⊆ N) :
    (∑ l ∈ N, ∑ w ∈ N, forward G q v m T l w x) =
      m x * ∑ l ∈ T x, ∑ w ∈ T x,
        if l ≠ w ∧ ¬ G.Adj l w then pairMass G q v x l w else 0 := by
  rw [← sum_subset (f := fun l => ∑ w ∈ N, forward G q v m T l w x)
    hT (fun l _ hl => by simp [forward,hl]), mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [← sum_subset (f := fun w => forward G q v m T l w x)
    hT (fun w _ hw => by simp [forward,hw]), mul_sum]
  exact sum_congr rfl fun w hw => by simp [forward,hl,hw,mul_ite]

theorem sum_imageWeight (hd : G.degree v ≤ q) (x : V → ℕ) (hm : 0 ≤ m x) :
    (∑ l ∈ N, ∑ w ∈ N, imageWeight G v m l w x) ≤
      2 * Real.exp 6 * (m x * availCard G L x v) := by
  simp only [imageWeight, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left (twin_count G q v x hd)
    (mul_nonneg (Real.exp_pos _).le hm)).trans_eq (by ring)

theorem sum_single (hd : G.degree v ≤ q) :
    8 * (∑ l ∈ N, ∑ w ∈ N, (single G q f l + single G q f w)) ≤
      24 * q * ∑ l ∈ N, single G q f l := by
  have hh : ((N).card : ℝ) ≤ q := by rw [G.card_neighborFinset_eq_degree]; exact_mod_cast hd
  have hn : 0 ≤ ∑ l ∈ N, single G q f l := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linear_combination 16 * (∑ l ∈ N, single G q f l) * hh + 8 * mul_nonneg (Nat.cast_nonneg q) hn

theorem sum_charge (g : V → V → (V → ℕ) → ℝ) :
    (∑ l ∈ N, ∑ w ∈ N, ∑ x ∈ X, f x ^ 2 * g l w x) =
      ∑ x ∈ X, f x ^ 2 * ∑ l ∈ N, ∑ w ∈ N, g l w x := by
  simp only [mul_sum]
  rw [sum_comm (s := X)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pair_total (hd : G.degree v ≤ q) (hm : ∀ x ∈ X, 0 ≤ m x ∧ m x ≤ 1)
    (hs : ∀ x ∈ X, ∀ y ∈ X, (univ.filter fun i : V => x i ≠ y i).card ≤ 2 →
      m x ≤ Real.exp 6 * m y) :
    (∑ x ∈ X, f x ^ 2 * ∑ l ∈ N, ∑ w ∈ N, forward G q v m T l w x) ≤
      4 * Real.exp 6 * (∑ x ∈ X, f x ^ 2 * (m x * availCard G L x v)) +
      24 * q * ∑ l ∈ N, single G q f l := by
  have h := sum_le_sum (s := N) (fun l _ => sum_le_sum (s := N)
    (fun w _ => pair G q v f m T hm hs l w))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_charge, sum_charge] at h
  have hsingle := sum_single G q v f hd
  simp only [sum_add_distrib] at hsingle
  refine h.trans (add_le_add ?_ hsingle)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun x hx => ?_
  linear_combination 2 * f x ^ 2 * sum_imageWeight G q v m hd x (hm x hx).1

theorem total (hd : G.degree v ≤ q) (hm : ∀ x ∈ X, 0 ≤ m x ∧ m x ≤ 1)
    (hs : ∀ x ∈ X, ∀ y ∈ X, (univ.filter fun i : V => x i ≠ y i).card ≤ 2 →
      m x ≤ Real.exp 6 * m y)
    (hT : ∀ x ∈ X, T x ⊆ N)
    {J : ℝ} (hJ : 0 ≤ J)
    (ho : ∀ x ∈ X, ∀ l ∈ T x, (availCard G L x l : ℝ) ≤
      4 * ((avail G L x v ∩ avail G L x l).card : ℝ))
    (ha : ∀ x ∈ X, ∀ l ∈ T x, 1 + ((G.neighborFinset l ∩ T x).card : ℝ) ≤
      J * availCard G L x l) :
    (∑ x ∈ X, f x ^ 2 * (m x * (T x).card)) ≤
      (32 * (1 + J) + 4 * Real.exp 6) * (∑ x ∈ X, f x ^ 2 * (m x * availCard G L x v)) +
      24 * q * ∑ l ∈ N, single G q f l := by
  rw [add_mul (32 * _), add_assoc]
  refine le_trans ?_ (add_le_add le_rfl (pair_total G q v f m T hd hm hs))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [forward_sum G q v m T x (hT x hx)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (count G q v x (T x) hx hJ (ho x hx) (ha x hx))
      (hm x hx).1) (sq_nonneg _)).trans_eq (by ring)

end
end Endpoint.PaletteFloor.Collision
