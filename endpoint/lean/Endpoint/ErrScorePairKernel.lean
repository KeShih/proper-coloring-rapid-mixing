import Endpoint.JointReportParent

/-! # The row estimate for the comparison kernel -/

open Finset
open scoped Classical

noncomputable section
namespace Endpoint.Masks

variable {Y : Type*} [Fintype Y] (K : Y → Y → ℝ) (p e : Y → ℝ)

def compareScore (z : Y) := ∑ y, K z y / p z * (e y - e z)

def compareCost := ∑ z, ∑ y, K z y * (e z - e y) ^ 2

lemma compare_zero (z y : Y) (h : ∀ i j, 0 ≤ K i j) {M : ℝ}
    (hb : ∀ i, ∑ j, K i j ≤ M * p i) (hz : p z = 0) : K z y = 0 :=
  le_antisymm ((single_le_sum (f := K z) (fun i _ => h z i) (mem_univ y)).trans
    ((hb z).trans_eq (by rw [hz, mul_zero]))) (h z y)

lemma compare_sq (hn : ∀ i j, 0 ≤ K i j) (hp : ∀ z, 0 ≤ p z)
    {M : ℝ} (hb : ∀ i, ∑ j, K i j ≤ M * p i) :
    avg p (fun z => compareScore K p e z ^ 2) ≤ M * compareCost K e := by
  unfold avg compareScore compareCost
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h1 : (∑ y, K z y / p z * (e y - e z)) ^ 2 ≤
      (∑ y, K z y / p z) * ∑ y, K z y / p z * (e y - e z) ^ 2 :=
    avg_sq (fun y => div_nonneg (hn z y) (hp z)) (fun y => e y - e z)
  refine (mul_le_mul_of_nonneg_left h1 (hp z)).trans ?_
  rcases (hp z).eq_or_lt with h|h
  · simp [← h,compare_zero K p z _ hn hb h.symm]
  rw [← mul_assoc, ← sum_div, mul_div_cancel₀ _ h.ne']
  refine (mul_le_mul_of_nonneg_right (hb z) (sum_nonneg fun y _ =>
    mul_nonneg (div_nonneg (hn z y) h.le) (sq_nonneg _))).trans_eq ?_
  rw [mul_assoc, mul_sum (a := p z)]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ h.ne',sub_sq_comm]

end Endpoint.Masks
end
