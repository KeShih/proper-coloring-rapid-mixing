import Mathlib

/-! Proposition 7.2, the cost of reading one color through a reversible rate matrix
bounded by `min (m a * h b) (m b * h a)`. -/

set_option autoImplicit false
open Finset

namespace NL

variable {α : Type*} [DecidableEq α]

/-- The kernel `min (r a) (r b)` is positive semidefinite. -/
theorem min_kernel (D : Finset α) : ∀ (r y : α → ℝ), (∀ a ∈ D, 0 ≤ r a) →
    0 ≤ ∑ a ∈ D, ∑ b ∈ D, min (r a) (r b) * (y a * y b) := by
  induction D using Finset.strongInduction with
  | H D ih =>
    intro r y hr
    rcases D.eq_empty_or_nonempty with rfl | hD
    · simp
    obtain ⟨c, hc, hmin⟩ := exists_min_image D r hD
    have h1 : ∑ a ∈ D, ∑ b ∈ D, min (r a) (r b) * (y a * y b) =
        r c * (∑ a ∈ D, y a) ^ 2 +
          ∑ a ∈ D, ∑ b ∈ D, min (r a - r c) (r b - r c) * (y a * y b) := by
      rw [sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [min_sub_sub_right]
      ring
    have h2 : ∑ a ∈ D, ∑ b ∈ D, min (r a - r c) (r b - r c) * (y a * y b) =
        ∑ a ∈ D.erase c, ∑ b ∈ D.erase c, min (r a - r c) (r b - r c) * (y a * y b) := by
      have h0 : ∀ a ∈ D, min (r a - r c) (r c - r c) = 0 := fun a ha => by
        rw [sub_self]; exact min_eq_right (sub_nonneg.mpr (hmin a ha))
      have h0' : ∀ a ∈ D, min (r c - r c) (r a - r c) = 0 := fun a ha => by
        rw [min_comm]; exact h0 a ha
      rw [← add_sum_erase D _ hc, sum_eq_zero fun b hb => by rw [h0' b hb, zero_mul], zero_add]
      refine sum_congr rfl fun a ha => ?_
      rw [← add_sum_erase D _ hc, h0 a (mem_of_mem_erase ha), zero_mul, zero_add]
    rw [h1, h2]
    refine add_nonneg (mul_nonneg (hr c hc) (sq_nonneg _)) ?_
    exact ih _ (erase_ssubset hc) (fun a => r a - r c) y fun a ha =>
      sub_nonneg.mpr (hmin a (mem_of_mem_erase ha))

/-- Twice the inequality of page 23, with both orientations of every pair. -/
theorem layer (D : Finset α) (m h u : α → ℝ) (hm : ∀ a ∈ D, 0 ≤ m a) (hh : ∀ a ∈ D, 0 < h a) :
    ∑ a ∈ D, ∑ b ∈ D, min (m a * h b) (m b * h a) * (u a - u b) ^ 2 ≤
      2 * ((∑ a ∈ D, h a) * ∑ a ∈ D, m a * u a ^ 2) := by
  have hr : ∀ a ∈ D, 0 ≤ m a / h a := fun a ha => div_nonneg (hm a ha) (hh a ha).le
  have hk := min_kernel D (fun a => m a / h a) (fun a => h a * u a) hr
  have e : ∀ a ∈ D, ∀ b ∈ D, min (m a * h b) (m b * h a) =
      min (m a / h a) (m b / h b) * (h a * h b) := by
    intro a ha b hb
    have h1 := hh a ha
    have h2 := hh b hb
    rw [min_mul_of_nonneg _ _ (by positivity)]
    congr 1 <;> field_simp
  have step : ∀ a ∈ D, ∀ b ∈ D, min (m a * h b) (m b * h a) * (u a - u b) ^ 2 ≤
      (m a * u a ^ 2 * h b + h a * (m b * u b ^ 2)) -
        2 * (min (m a / h a) (m b / h b) * ((h a * u a) * (h b * u b))) := by
    intro a ha b hb
    have h1 := min_le_left (m a * h b) (m b * h a)
    have h2 := min_le_right (m a * h b) (m b * h a)
    have e' := e a ha b hb
    have : min (m a / h a) (m b / h b) * ((h a * u a) * (h b * u b)) =
        min (m a * h b) (m b * h a) * (u a * u b) := by rw [e']; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (u a)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (u b))]
  refine (sum_le_sum fun a ha => sum_le_sum fun b hb => step a ha b hb).trans ?_
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  nlinarith

end NL
