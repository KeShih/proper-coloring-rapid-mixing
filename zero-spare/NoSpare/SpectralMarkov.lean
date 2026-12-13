import ColoringFiveQuarters.Consequences

/-! # Weighted reversible lazy chains

The weights may be unnormalized. The one-step square bound follows by
retaining half of the diagonal mass in the conditional second moment.
-/

open Finset ColoringFiveQuarters

namespace NoSpare

variable {α : Type*}

/-- Reversibility with positive weights and holding probability at least one half. -/
structure Lazy (A : Finset α) (W : α → ℝ) (P : α → α → ℝ) : Prop where
  pos : ∀ x ∈ A, 0 < W x
  nonneg : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ P x y
  row : ∀ x ∈ A, ∑ y ∈ A, P x y = 1
  rev : ∀ x ∈ A, ∀ y ∈ A, W x * P x y = W y * P y x
  hold : ∀ x ∈ A, 1 / 2 ≤ P x x

namespace Lazy

variable {A : Finset α} {W : α → ℝ} {P : α → α → ℝ}

/-- Detailed balance preserves the weighted mean. -/
theorem stationary (h : Lazy A W P) (f : α → ℝ) :
    (∑ x ∈ A, W x * markovApply A P f x) = ∑ x ∈ A, W x * f x := by
  unfold markovApply
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_mul, sum_congr rfl (fun x hx => h.rev x hx y hy), ← mul_sum,
    h.row y hy, mul_one]

/-- Jensen's inequality for the residual kernel obtained by removing
half the diagonal mass. Its conditional mean is twice Pf minus f. -/
private theorem row_square (h : Lazy A W P) (f : α → ℝ) {x : α} (hx : x ∈ A) :
    2 * (markovApply A P f x)^2 ≤
      markovApply A P (fun y => (f y)^2) x + 2 * f x * markovApply A P f x - (f x)^2 := by
  let b := 2 * markovApply A P f x - f x
  have hh : 1 / 2 * (f x - b)^2 ≤ ∑ y ∈ A, P x y * (f y - b)^2 :=
    (mul_le_mul_of_nonneg_right (h.hold x hx) (sq_nonneg _)).trans
      (single_le_sum (f := fun y => P x y * (f y - b)^2)
        (fun y hy => mul_nonneg (h.nonneg x hx y hy) (sq_nonneg _)) hx)
  have he (y : α) : P x y * (f y - b)^2 =
      P x y * (f y)^2 - (P x y * f y) * (2*b) + P x y * b^2 := by ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, h.row x hx] at hh
  unfold b markovApply at *
  linarith only [hh]

/-- The squared norm after one step is at most the one-step correlation. -/
theorem sq_le (h : Lazy A W P) (f : α → ℝ) :
    (∑ x ∈ A, W x * (markovApply A P f x)^2) ≤
      ∑ x ∈ A, W x * f x * markovApply A P f x := by
  have hbound :
      (∑ x ∈ A, 2 * (W x * (markovApply A P f x)^2)) ≤
      ∑ x ∈ A, (W x * markovApply A P (fun y => (f y)^2) x +
        2 * (W x * f x * markovApply A P f x) - W x * (f x)^2) := by
    refine sum_le_sum fun x hx => ?_
    linarith only [mul_le_mul_of_nonneg_left (h.row_square f hx) (h.pos x hx).le]
  rw [sum_sub_distrib, sum_add_distrib, h.stationary, ← mul_sum, ← mul_sum] at hbound
  linarith only [hbound]

/-- Any finite walk from a supported state gives a probability law. -/
theorem pow_row [DecidableEq α] (h : Lazy A W P) {x : α} (hx : x ∈ A) (t : ℕ) :
    (∀ y ∈ A, 0 ≤ markovPow A P t x y) ∧ ∑ y ∈ A, markovPow A P t x y = 1 := by
  induction t generalizing x with
  | zero =>
    constructor
    · intro y _
      rw [markovPow]
      split <;> norm_num
    · simp [markovPow, hx]
  | succ t ih =>
    constructor
    · intro y hy
      rw [markovPow]
      exact sum_nonneg fun z hz =>
        mul_nonneg (h.nonneg x hx z hz) ((ih hz).1 y hy)
    · simp only [markovPow]
      rw [sum_comm]
      refine (sum_congr rfl fun z hz => ?_).trans (h.row x hx)
      rw [← mul_sum, (ih hz).2, mul_one]

end Lazy
end NoSpare
