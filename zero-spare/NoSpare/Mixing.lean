import NoSpare.SpectralMarkov
import NoSpare.SpectralExp

/-! # Event bounds for a lazy chain reversible for unnormalized weights

The gap is stated as a Poincaré inequality in Dirichlet form. With a warm
start `x₀`, the squared event error after `t` steps is at most
`exp (-γ t) · Z / W x₀`.
-/

open Finset ColoringFiveQuarters

namespace NoSpare

variable {α : Type*} [DecidableEq α]

/-- Weighted Poincaré inequality with constant `1/γ`, unnormalized weights. -/
def WGap (A : Finset α) (W : α → ℝ) (P : α → α → ℝ) (γ : ℝ) : Prop :=
  ∀ f : α → ℝ, γ * (∑ x ∈ A, W x * f x ^ 2 - (∑ x ∈ A, W x * f x) ^ 2 / ∑ x ∈ A, W x) ≤
    (1 / 2) * ∑ x ∈ A, ∑ y ∈ A, W x * P x y * (f x - f y) ^ 2

namespace Lazy

variable {A : Finset α} {W : α → ℝ} {P : α → α → ℝ} {γ : ℝ}

omit [DecidableEq α] in
/-- Reversible Dirichlet identity: the one-step defect is half the Dirichlet form. -/
theorem dirichlet (h : Lazy A W P) (f : α → ℝ) :
    ∑ x ∈ A, W x * f x * (f x - markovApply A P f x) =
      (1 / 2) * ∑ x ∈ A, ∑ y ∈ A, W x * P x y * (f x - f y) ^ 2 := by
  have h1 : ∑ x ∈ A, W x * f x * (f x - markovApply A P f x) =
      ∑ x ∈ A, ∑ y ∈ A, W x * P x y * f x * (f x - f y) := by
    refine sum_congr rfl fun x hx => ?_
    unfold markovApply
    calc W x * f x * (f x - ∑ y ∈ A, P x y * f y)
        = W x * f x * ((∑ y ∈ A, P x y) * f x - ∑ y ∈ A, P x y * f y) := by
          rw [h.row x hx, one_mul]
      _ = _ := by
          rw [sum_mul, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun y _ => by ring
  have h2 : ∑ x ∈ A, ∑ y ∈ A, W x * P x y * f y * (f y - f x) =
      ∑ x ∈ A, ∑ y ∈ A, W x * P x y * f x * (f x - f y) := by
    rw [sum_comm]
    exact sum_congr rfl fun y hy => sum_congr rfl fun x hx => by rw [h.rev x hx y hy]
  have h3 : ∑ x ∈ A, ∑ y ∈ A, W x * P x y * (f x - f y) ^ 2 =
      ∑ x ∈ A, ∑ y ∈ A, W x * P x y * f x * (f x - f y) +
      ∑ x ∈ A, ∑ y ∈ A, W x * P x y * f y * (f y - f x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [h1, h3, h2]
  ring

omit [DecidableEq α] in
/-- One step contracts the weighted square of a mean-zero function by `1 - γ`. -/
theorem contract (h : Lazy A W P) (hg : WGap A W P γ) (f : α → ℝ)
    (hf : ∑ x ∈ A, W x * f x = 0) :
    ∑ x ∈ A, W x * (markovApply A P f x) ^ 2 ≤ (1 - γ) * ∑ x ∈ A, W x * f x ^ 2 := by
  have h1 := h.sq_le f
  have h2 := h.dirichlet f
  have h3 := hg f
  rw [hf, zero_pow two_ne_zero, zero_div, sub_zero] at h3
  have h4 : ∑ x ∈ A, W x * f x * (f x - markovApply A P f x) =
      ∑ x ∈ A, W x * f x ^ 2 - ∑ x ∈ A, W x * f x * markovApply A P f x := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h5 : (1 - γ) * ∑ x ∈ A, W x * f x ^ 2 =
      ∑ x ∈ A, W x * f x ^ 2 - γ * ∑ x ∈ A, W x * f x ^ 2 := by ring
  linarith

/-- Squared event error after `t` steps from `x₀`. -/
theorem event_sq (h : Lazy A W P) (hg : WGap A W P γ) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {x₀ : α} (hx₀ : x₀ ∈ A) (E : α → Prop) [DecidablePred E] (t : ℕ) :
    W x₀ * ((∑ y ∈ A, markovPow A P t x₀ y * (if E y then 1 else 0)) -
      (∑ y ∈ A, if E y then W y else 0) / ∑ y ∈ A, W y) ^ 2 ≤
      Real.exp (-(γ * t)) * ∑ y ∈ A, W y := by
  set Z := ∑ y ∈ A, W y with hZdef
  have hZ : 0 < Z := sum_pos (fun x hx => h.pos x hx) ⟨x₀, hx₀⟩
  have hW0 := h.pos x₀ hx₀
  let f : ℕ → α → ℝ := fun s y => markovPow A P s x₀ y / W y - 1 / Z
  have hf (s : ℕ) (y : α) : f s y = markovPow A P s x₀ y / W y - 1 / Z := rfl
  -- The centred densities have weighted mean zero.
  have hmean (s : ℕ) : ∑ y ∈ A, W y * f s y = 0 := by
    have e : ∀ y ∈ A, W y * f s y = markovPow A P s x₀ y - W y / Z := by
      intro y hy
      rw [hf]
      field_simp [(h.pos y hy).ne']
    rw [sum_congr rfl e, sum_sub_distrib, (h.pow_row hx₀ s).2, ← sum_div,
      div_self hZ.ne', sub_self]
  -- By reversibility the densities evolve by the kernel itself.
  have hstep (s : ℕ) : ∀ y ∈ A, f (s + 1) y = markovApply A P (f s) y := by
    intro y hy
    have hWy := (h.pos y hy).ne'
    unfold markovApply
    simp only [hf]
    rw [markovPow_succ_right A P s x₀ hx₀ y hy]
    have e1 : ∑ z ∈ A, P y z * (markovPow A P s x₀ z / W z - 1 / Z) =
        ∑ z ∈ A, P y z * (markovPow A P s x₀ z / W z) - (∑ z ∈ A, P y z) * (1 / Z) := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [e1, h.row y hy, one_mul, sum_div]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    have hWz := (h.pos z hz).ne'
    have hr := h.rev z hz y hy
    field_simp
    linear_combination markovPow A P s x₀ z * hr
  -- Geometric contraction of the weighted square.
  have hcontr (s : ℕ) :
      ∑ y ∈ A, W y * f s y ^ 2 ≤ (1 - γ) ^ s * ∑ y ∈ A, W y * f 0 y ^ 2 := by
    induction s with
    | zero => simp
    | succ s ih =>
      have e : ∑ y ∈ A, W y * f (s + 1) y ^ 2 =
          ∑ y ∈ A, W y * markovApply A P (f s) y ^ 2 :=
        sum_congr rfl fun y hy => by rw [hstep s y hy]
      rw [e, pow_succ]
      calc _ ≤ (1 - γ) * ∑ y ∈ A, W y * f s y ^ 2 := h.contract hg (f s) (hmean s)
        _ ≤ (1 - γ) * ((1 - γ) ^ s * ∑ y ∈ A, W y * f 0 y ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring
  -- The initial weighted square is at most `1 / W x₀`.
  have hinit : ∑ y ∈ A, W y * f 0 y ^ 2 ≤ 1 / W x₀ := by
    have e : ∀ y ∈ A, W y * f 0 y ^ 2 =
        (if x₀ = y then 1 / W x₀ else 0) - 2 * (1 / Z) * (if x₀ = y then 1 else 0) +
          (1 / Z) ^ 2 * W y := by
      intro y hy
      have hWy := (h.pos y hy).ne'
      rw [hf]
      simp only [markovPow]
      split_ifs with hxy
      · subst hxy
        field_simp
        ring
      · field_simp
        ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_ite_eq A x₀, sum_ite_eq A x₀, if_pos hx₀, if_pos hx₀, ← hZdef]
    have : (1 / Z) ^ 2 * Z = 1 / Z := by field_simp
    rw [this]
    have : 0 < 1 / Z := by positivity
    linarith
  -- The event error is a weighted correlation with the centred density.
  have herr : (∑ y ∈ A, markovPow A P t x₀ y * (if E y then 1 else 0)) -
      (∑ y ∈ A, if E y then W y else 0) / Z =
      ∑ y ∈ A, W y * f t y * (if E y then 1 else 0) := by
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    have hWy := (h.pos y hy).ne'
    rw [hf]
    split_ifs
    · field_simp
    · simp
  have hcs : (∑ y ∈ A, W y * f t y * (if E y then 1 else 0)) ^ 2 ≤
      (∑ y ∈ A, W y * f t y ^ 2) * ∑ y ∈ A, (if E y then W y else 0) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul A
      (fun y hy => mul_nonneg (h.pos y hy).le (sq_nonneg _))
      (fun y hy => by split_ifs <;> simp [(h.pos y hy).le]) (fun y _ => ?_)
    split_ifs <;> apply le_of_eq <;> ring
  have hEZ : ∑ y ∈ A, (if E y then W y else 0) ≤ Z :=
    sum_le_sum fun y hy => by split_ifs <;> simp [(h.pos y hy).le]
  have hE0 : 0 ≤ ∑ y ∈ A, (if E y then W y else 0) :=
    sum_nonneg fun y hy => by split_ifs <;> simp [(h.pos y hy).le]
  have hS0 : 0 ≤ ∑ y ∈ A, W y * f t y ^ 2 :=
    sum_nonneg fun y hy => mul_nonneg (h.pos y hy).le (sq_nonneg _)
  have hγp : 0 ≤ 1 - γ := by linarith
  have hexp : (1 - γ) ^ t ≤ Real.exp (-(γ * t)) := by
    rw [show -(γ * (t : ℝ)) = (t : ℝ) * (-γ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hγp (by linarith [Real.add_one_le_exp (-γ)]) t
  have hpow0 : 0 ≤ (1 - γ) ^ t := pow_nonneg hγp t
  rw [herr]
  calc W x₀ * (∑ y ∈ A, W y * f t y * (if E y then 1 else 0)) ^ 2
      ≤ W x₀ * ((∑ y ∈ A, W y * f t y ^ 2) * Z) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hEZ hS0)) hW0.le
    _ ≤ W x₀ * (((1 - γ) ^ t * (1 / W x₀)) * Z) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hZ.le) hW0.le
        exact (hcontr t).trans (mul_le_mul_of_nonneg_left hinit hpow0)
    _ = (1 - γ) ^ t * Z := by field_simp
    _ ≤ Real.exp (-(γ * t)) * Z := mul_le_mul_of_nonneg_right hexp hZ.le

/-- A logarithmic warm-start budget suffices for event error `η`. -/
theorem event_bias (h : Lazy A W P) (hg : WGap A W P γ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {x₀ : α} (hx₀ : x₀ ∈ A) {η : ℝ} (hη : 0 < η) {t : ℕ}
    (ht : (Real.log ((∑ y ∈ A, W y) / W x₀) + 2 * Real.log (1 / η)) / γ ≤ t)
    (E : α → Prop) [DecidablePred E] :
    |(∑ y ∈ A, markovPow A P t x₀ y * (if E y then 1 else 0)) -
      (∑ y ∈ A, if E y then W y else 0) / ∑ y ∈ A, W y| ≤ η :=
  weighted_exp_bound (sum_pos (fun x hx => h.pos x hx) ⟨x₀, hx₀⟩) (h.pos x₀ hx₀) hγ hη ht
    (h.event_sq hg hγ.le hγ1 hx₀ E t)

end Lazy
end NoSpare
