import ColoringFiveQuarters.Consequences

/-! # Event probabilities for finite-time runs of a reversible chain -/

open Finset ColoringFiveQuarters

namespace SpareOne

variable {α : Type*} [DecidableEq α] {Ω₀ : Finset α} {M : α → α → ℝ} {σ : α}

/-- Every row of the iterated transition kernel is a probability distribution. -/
theorem pow_row (hM : IsRevPSDChain Ω₀ M) (hσ : σ ∈ Ω₀) (t : ℕ) :
    (∀ x ∈ Ω₀, 0 ≤ markovPow Ω₀ M t σ x) ∧
      ∑ x ∈ Ω₀, markovPow Ω₀ M t σ x = 1 := by
  induction t generalizing σ with
  | zero =>
    constructor
    · intro x _
      rw [markovPow]
      split <;> norm_num
    · simp [markovPow, hσ]
  | succ t ih =>
    constructor
    · intro x hx
      rw [markovPow]
      exact sum_nonneg fun y hy =>
        mul_nonneg (hM.nonneg σ hσ y hy) ((ih hy).1 x hx)
    · simp only [markovPow]
      rw [sum_comm]
      refine (sum_congr rfl fun y hy => ?_).trans (hM.row_sum σ hσ)
      rw [← mul_sum, (ih hy).2, mul_one]

theorem event_bounds (hM : IsRevPSDChain Ω₀ M) (hσ : σ ∈ Ω₀) (t : ℕ)
    (E : α → Prop) [DecidablePred E] :
    0 ≤ (∑ x ∈ Ω₀, markovPow Ω₀ M t σ x * (if E x then (1 : ℝ) else 0)) ∧
      (∑ x ∈ Ω₀, markovPow Ω₀ M t σ x * (if E x then (1 : ℝ) else 0)) ≤ 1 := by
  obtain ⟨hn, hs⟩ := pow_row hM hσ t
  constructor
  · refine sum_nonneg fun x hx => mul_nonneg (hn x hx) ?_
    split <;> norm_num
  · apply le_trans _ hs.le
    refine sum_le_sum fun x hx => ?_
    split
    · simp
    · simpa using hn x hx

/-- Center the indicator at 1/2 so the triangle inequality costs exactly TV. -/
theorem event_bias_sharp (hM : IsRevPSDChain Ω₀ M) (hσ : σ ∈ Ω₀) (t : ℕ)
    (E : α → Prop) [DecidablePred E] :
    |(∑ x ∈ Ω₀, markovPow Ω₀ M t σ x * (if E x then (1 : ℝ) else 0)) -
      finE Ω₀ (fun x => if E x then 1 else 0)| ≤
        tvDist Ω₀ (fun y => markovPow Ω₀ M t σ y) := by
  let d := fun x => markovPow Ω₀ M t σ x - 1 / (Ω₀.card : ℝ)
  let f := fun x => if E x then (1 : ℝ) else 0
  have hn : (Ω₀.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show Ω₀.Nonempty from ⟨σ, hσ⟩)).ne'
  have hz : ∑ x ∈ Ω₀, d x = 0 := by
    dsimp only [d]
    rw [sum_sub_distrib, (pow_row hM hσ t).2, sum_const, nsmul_eq_mul,
      mul_one_div, div_self hn, sub_self]
  have he :
      (∑ x ∈ Ω₀, markovPow Ω₀ M t σ x * f x) - finE Ω₀ f =
      ∑ x ∈ Ω₀, d x * (f x - 1 / 2) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero]
    unfold finE
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp only [d]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ?_
  change ∑ x ∈ Ω₀, |d x * (f x - 1 / 2)| ≤ 1 / 2 * ∑ x ∈ Ω₀, |d x|
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold f; split <;> norm_num) (abs_nonneg _)

theorem event_bias (hM : IsRevPSDChain Ω₀ M) (hσ : σ ∈ Ω₀) (t : ℕ)
    (E : α → Prop) [DecidablePred E] :
    |(∑ x ∈ Ω₀, markovPow Ω₀ M t σ x * (if E x then (1 : ℝ) else 0)) -
      finE Ω₀ (fun x => if E x then 1 else 0)| ≤
        2 * tvDist Ω₀ (fun y => markovPow Ω₀ M t σ y) := by
  have h := event_bias_sharp hM hσ t E
  exact h.trans (le_mul_of_one_le_left ((abs_nonneg _).trans h) (by norm_num))

end SpareOne
