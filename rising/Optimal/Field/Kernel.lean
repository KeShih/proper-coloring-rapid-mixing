import Optimal.Base

/-! # The one-site energy bound for weighted palettes

The minimum kernel at the ratios of marginal mass to activity is positive
semidefinite. Removing a smallest ratio splits off a nonnegative square.
-/

open Finset

namespace Optimal.Field

private lemma min_psd (A : Finset ℕ) (r v : ℕ → ℝ) (hr : ∀ a ∈ A, 0 ≤ r a) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, min (r a) (r b) * v a * v b := by
  induction A using Finset.strongInductionOn generalizing r with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with hA | hA
    · simp [hA]
    obtain ⟨c, hc, hmin⟩ := A.exists_min_image r hA
    let d := fun a => r a - r c
    have hd (a) (ha : a ∈ A) : 0 ≤ d a := sub_nonneg.mpr (hmin a ha)
    have dc : d c = 0 := sub_self _
    have he : (∑ a ∈ A, ∑ b ∈ A, min (d a) (d b) * v a * v b) =
        ∑ a ∈ A.erase c, ∑ b ∈ A.erase c, min (d a) (d b) * v a * v b := by
      have hz : (∑ b ∈ A, min (d c) (d b) * v c * v b) = 0 := by
        refine sum_eq_zero fun b hb => ?_
        simp [dc, min_eq_left (hd b hb)]
      rw [← sum_erase_add _ _ hc, hz, add_zero]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_erase_eq_sub hc]
      simp [dc, min_eq_right (hd a (mem_of_mem_erase ha))]
    have hadd (a b : ℕ) : min (r a) (r b) * v a * v b =
        min (d a) (d b) * v a * v b + r c * (v a * v b) := by
      unfold d
      rcases le_total (r a) (r b) with h | h
      · rw [min_eq_left h, min_eq_left (sub_le_sub h (le_refl (r c)))]
        ring
      · rw [min_eq_right h, min_eq_right (sub_le_sub h (le_refl (r c)))]
        ring
    simp_rw [hadd, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [he]
    exact add_nonneg (ih _ (erase_ssubset hc) d fun a ha => hd a (mem_of_mem_erase ha))
      (mul_nonneg (hr c hc) (mul_self_nonneg _))

private lemma weighted_min_psd (A : Finset ℕ) (p h u : ℕ → ℝ)
    (hp : ∀ a ∈ A, 0 ≤ p a) (hh : ∀ a ∈ A, 0 < h a) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, min (p a * h b) (p b * h a) * u a * u b := by
  refine le_trans (min_psd A (fun a => p a / h a) (fun a => h a * u a)
    fun a ha => div_nonneg (hp a ha) (hh a ha).le) (le_of_eq ?_)
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ha' := hh a ha
  have hb' := hh b hb
  rcases le_total (p a / h a) (p b / h b) with hle | hle
  · rw [min_eq_left hle, min_eq_left ((div_le_div_iff₀ ha' hb').mp hle)]
    field_simp
  · rw [min_eq_right hle, min_eq_right ((div_le_div_iff₀ hb' ha').mp hle)]
    field_simp

/-- Bound the ordered-pair energy by the activity sum times the second moment. -/
theorem min_kernel (A : Finset ℕ) (p h u : ℕ → ℝ)
    (hp : ∀ a ∈ A, 0 ≤ p a) (hh : ∀ a ∈ A, 0 < h a) :
    (∑ a ∈ A, ∑ b ∈ A, min (p a * h b) (p b * h a) * (u a - u b)^2) ≤
      2 * (∑ a ∈ A, h a) * (∑ a ∈ A, p a * u a^2) := by
  let K := fun a b => min (p a * h b) (p b * h a)
  let w := fun a => p a * u a^2
  have hb (a b : ℕ) : K a b * (u a - u b)^2 + 2 * (K a b * u a * u b)
      ≤ w a * h b + h a * w b := by
    have h₁ : K a b ≤ p a * h b := min_le_left _ _
    have h₂ : K a b ≤ p b * h a := min_le_right _ _
    unfold w
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (u a)),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (u b))]
  have hsum := sum_le_sum (s := A) fun a _ => sum_le_sum (s := A) fun b _ => hb a b
  simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  have hpsd : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, K a b * u a * u b :=
    weighted_min_psd A p h u hp hh
  change (∑ a ∈ A, ∑ b ∈ A, K a b * (u a - u b)^2) ≤
    2 * (∑ a ∈ A, h a) * (∑ a ∈ A, w a)
  linarith only [hsum, hpsd]

end Optimal.Field
