import Mathlib

/-!
# Truncating a weighted tree search

Under a fixed root color the products of tree penalties have total mass
at most one. The discarded weight in the separate product measure of the
site laws is small, regardless of the number of possible assignments.
-/

open Finset
noncomputable section
namespace Rising.Prefix

variable {X Y : Type*} [Fintype X] [Fintype Y]

structure Budget (u : X → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  mass : ∑ i, u i ≤ 1

theorem extension {u : X → ℝ} {P : X → Y → ℝ} (h : Budget u)
    (hp : ∀ i, Budget (P i)) : Budget (fun t : X × Y => u t.1 * P t.1 t.2) := by
  constructor
  · exact fun t => mul_nonneg (h.nn _) ((hp _).nn _)
  rw [Fintype.sum_prod_type]
  exact le_trans (sum_le_sum fun i _ => by
    change (∑ y, u i * P i y) ≤ u i
    rw [← mul_sum]
    exact mul_le_of_le_one_right (h.nn _) (hp i).mass) h.mass

theorem count {u : X → ℝ} (h : Budget u) {r : ℝ} (hr : 0 < r) :
    ((univ.filter fun i => r ≤ u i).card:ℝ) ≤ 1/r := by
  rw [le_div_iff₀ hr,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g:=u) (fun i hi => (mem_filter.mp hi).2)) ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h.nn i)).trans h.mass

theorem discarded {μ : X → ℝ} (h : Budget μ) {u g : X → ℝ} {r b : ℝ}
    (hr : 0 ≤ r) (hb : 0 ≤ b) (hg : ∀ i, |g i| ≤ b*u i) :
    |(∑ i, μ i * g i) - (∑ i ∈ univ.filter (fun x => r ≤ u x), μ i * g i)| ≤ b*r := by
  rw [sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, μ i*(b*r) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : r ≤ u i
      · rw [if_pos hi,sub_self,abs_zero]
        exact mul_nonneg (h.nn i) (mul_nonneg hb hr)
      · rw [if_neg hi,sub_zero,abs_mul,abs_of_nonneg (h.nn i)]
        exact mul_le_mul_of_nonneg_left
          ((hg i).trans (mul_le_mul_of_nonneg_left (not_le.mp hi).le hb)) (h.nn i)
    _ ≤ _ := by rw [← sum_mul];exact mul_le_of_le_one_left (mul_nonneg hb hr) h.mass

end Rising.Prefix
end
