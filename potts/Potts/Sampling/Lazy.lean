import ColoringFiveQuarters.Consequences

/-! # Lazy chains reversible for unnormalized weights, and kernel perturbation

A `Lazy` kernel on a finite set `A` is reversible for positive weights `W`
and holds with probability at least `1/2`. A Poincaré inequality `WGap`
(in the form `γ Var_W f ≤ Σ W f (f - P f)`) gives geometric contraction of
the centred density, hence for every event the error after `t` steps from
`x₀` satisfies `W x₀ · err² ≤ exp(-γ t) · Σ W` (technique of the
`delta-zero` chain, reproduced here). Applying it to the event where the
law exceeds the target bounds the `ℓ¹` distance.

For two stochastic kernels whose rows are `ε`-close in `ℓ¹`, the `t`-step
laws are `t ε`-close (`l1_markovPow_le`). A kernel that never leaves a
subset `B` has the same powers on `B` as on a larger set (`markovPow_restrict`).
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

variable {α : Type*}

/-- Reversibility with positive weights and holding probability at least one half. -/
structure Lazy (A : Finset α) (W : α → ℝ) (P : α → α → ℝ) : Prop where
  pos : ∀ x ∈ A, 0 < W x
  nonneg : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ P x y
  row : ∀ x ∈ A, ∑ y ∈ A, P x y = 1
  rev : ∀ x ∈ A, ∀ y ∈ A, W x * P x y = W y * P y x
  hold : ∀ x ∈ A, 1 / 2 ≤ P x x

/-- Weighted Poincaré inequality with constant `1/γ`, unnormalized weights. -/
def WGap (A : Finset α) (W : α → ℝ) (P : α → α → ℝ) (γ : ℝ) : Prop :=
  ∀ f : α → ℝ, γ * (∑ x ∈ A, W x * f x ^ 2 - (∑ x ∈ A, W x * f x) ^ 2 / ∑ x ∈ A, W x) ≤
    ∑ x ∈ A, W x * f x * (f x - markovApply A P f x)

/-- Rows of a stochastic kernel on `A`. -/
def Stoch (A : Finset α) (P : α → α → ℝ) : Prop :=
  ∀ x ∈ A, (∀ y ∈ A, 0 ≤ P x y) ∧ ∑ y ∈ A, P x y = 1

/-- The warm-start prefactor is the reciprocal stationary mass of the
initial state. The exponent controls a squared error. -/
theorem weighted_exp_bound {Z W γ η x : ℝ} {t : ℕ}
    (hZ : 0 < Z) (hW : 0 < W) (hγ : 0 < γ) (hη : 0 < η)
    (ht : (Real.log (Z / W) + 2 * Real.log (1 / η)) / γ ≤ (t : ℝ))
    (hx : W * x ^ 2 ≤ Real.exp (-(γ * t)) * Z) : |x| ≤ η := by
  have htime := (div_le_iff₀ hγ).mp ht
  rw [one_div, Real.log_inv] at htime
  have h : Real.exp (-(γ * t)) * (Z / W) ≤ η ^ 2 := by
    calc
      _ = Real.exp (-(γ * t) + Real.log (Z / W)) := by
        rw [Real.exp_add, Real.exp_log (div_pos hZ hW)]
      _ ≤ Real.exp (2 * Real.log η) := Real.exp_le_exp.mpr (by linarith)
      _ = η ^ 2 := by rw [two_mul, Real.exp_add, Real.exp_log hη, sq]
  have hx' : x ^ 2 ≤ η ^ 2 := by
    refine le_trans ?_ h
    rw [← mul_div_assoc, le_div_iff₀ hW, mul_comm]
    exact hx
  exact le_of_sq_le_sq (by simpa only [sq_abs] using hx') hη.le

namespace Lazy

variable {A : Finset α} {W : α → ℝ} {P : α → α → ℝ} {γ : ℝ}

theorem stoch (h : Lazy A W P) : Stoch A P := fun x hx => ⟨h.nonneg x hx, h.row x hx⟩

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
half the diagonal mass. Its conditional mean is twice `P f` minus `f`. -/
private theorem row_square (h : Lazy A W P) (f : α → ℝ) {x : α} (hx : x ∈ A) :
    2 * (markovApply A P f x) ^ 2 ≤
      markovApply A P (fun y => (f y) ^ 2) x + 2 * f x * markovApply A P f x - (f x) ^ 2 := by
  let b := 2 * markovApply A P f x - f x
  have hh : 1 / 2 * (f x - b) ^ 2 ≤ ∑ y ∈ A, P x y * (f y - b) ^ 2 :=
    (mul_le_mul_of_nonneg_right (h.hold x hx) (sq_nonneg _)).trans
      (single_le_sum (f := fun y => P x y * (f y - b) ^ 2)
        (fun y hy => mul_nonneg (h.nonneg x hx y hy) (sq_nonneg _)) hx)
  have he (y : α) : P x y * (f y - b) ^ 2 =
      P x y * (f y) ^ 2 - (P x y * f y) * (2 * b) + P x y * b ^ 2 := by ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, h.row x hx] at hh
  unfold b markovApply at *
  linarith only [hh]

/-- The squared norm after one step is at most the one-step correlation. -/
theorem sq_le (h : Lazy A W P) (f : α → ℝ) :
    (∑ x ∈ A, W x * (markovApply A P f x) ^ 2) ≤
      ∑ x ∈ A, W x * f x * markovApply A P f x := by
  have hbound :
      (∑ x ∈ A, 2 * (W x * (markovApply A P f x) ^ 2)) ≤
      ∑ x ∈ A, (W x * markovApply A P (fun y => (f y) ^ 2) x +
        2 * (W x * f x * markovApply A P f x) - W x * (f x) ^ 2) := by
    refine sum_le_sum fun x hx => ?_
    linarith only [mul_le_mul_of_nonneg_left (h.row_square f hx) (h.pos x hx).le]
  rw [sum_sub_distrib, sum_add_distrib, h.stationary, ← mul_sum, ← mul_sum] at hbound
  linarith only [hbound]

/-- One step contracts the weighted square of a mean-zero function by `1 - γ`. -/
theorem contract (h : Lazy A W P) (hg : WGap A W P γ) (f : α → ℝ)
    (hf : ∑ x ∈ A, W x * f x = 0) :
    ∑ x ∈ A, W x * (markovApply A P f x) ^ 2 ≤ (1 - γ) * ∑ x ∈ A, W x * f x ^ 2 := by
  have h1 := h.sq_le f
  have h3 := hg f
  rw [hf, zero_pow two_ne_zero, zero_div, sub_zero] at h3
  have h4 : ∑ x ∈ A, W x * f x * (f x - markovApply A P f x) =
      ∑ x ∈ A, W x * f x ^ 2 - ∑ x ∈ A, W x * f x * markovApply A P f x := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have h5 : (1 - γ) * ∑ x ∈ A, W x * f x ^ 2 =
      ∑ x ∈ A, W x * f x ^ 2 - γ * ∑ x ∈ A, W x * f x ^ 2 := by ring
  linarith

/-- Any finite walk from a supported state gives a probability law. -/
private theorem pow_row [DecidableEq α] (h : Lazy A W P) {x : α} (hx : x ∈ A) (t : ℕ) :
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

variable [DecidableEq α]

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

/-- The `ℓ¹` distance to the normalized weight after `t` steps is at most `2η`. -/
theorem l1_le (h : Lazy A W P) (hg : WGap A W P γ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {x₀ : α} (hx₀ : x₀ ∈ A) {η : ℝ} (hη : 0 < η) {t : ℕ}
    (ht : (Real.log ((∑ y ∈ A, W y) / W x₀) + 2 * Real.log (1 / η)) / γ ≤ t) :
    ∑ y ∈ A, |markovPow A P t x₀ y - W y / ∑ z ∈ A, W z| ≤ 2 * η := by
  classical
  set Z := ∑ z ∈ A, W z with hZdef
  have hZ : 0 < Z := sum_pos (fun x hx => h.pos x hx) ⟨x₀, hx₀⟩
  set d : α → ℝ := fun y => markovPow A P t x₀ y - W y / Z with hd
  have hsum : ∑ y ∈ A, d y = 0 := by
    simp only [hd]
    rw [sum_sub_distrib, (h.pow_row hx₀ t).2, ← sum_div, div_self hZ.ne', sub_self]
  let E : α → Prop := fun y => W y / Z < markovPow A P t x₀ y
  have hb := h.event_bias hg hγ hγ1 hx₀ hη ht E
  have hEd : (∑ y ∈ A, markovPow A P t x₀ y * (if E y then 1 else 0)) -
      (∑ y ∈ A, if E y then W y else 0) / Z = ∑ y ∈ A, if E y then d y else 0 := by
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [hd]
  rw [hEd] at hb
  have habs : ∀ y, |d y| = 2 * (if E y then d y else 0) - d y := by
    intro y
    by_cases hy : E y
    · have : 0 < d y := by simp only [hd]; exact sub_pos.mpr hy
      rw [if_pos hy, abs_of_pos this]; ring
    · have : d y ≤ 0 := by simp only [hd]; exact sub_nonpos.mpr (not_lt.mp hy)
      rw [if_neg hy, abs_of_nonpos this]; ring
  calc ∑ y ∈ A, |d y| = 2 * ∑ y ∈ A, (if E y then d y else 0) - ∑ y ∈ A, d y := by
        rw [sum_congr rfl fun y _ => habs y, sum_sub_distrib, mul_sum]
    _ ≤ 2 * η := by rw [hsum, sub_zero]; linarith [le_abs_self (∑ y ∈ A, if E y then d y else 0)]

end Lazy

section Perturb

variable [DecidableEq α] {A : Finset α} {P Q : α → α → ℝ}

/-- Powers of a stochastic kernel are stochastic. -/
theorem Stoch.pow (h : Stoch A P) {x : α} (hx : x ∈ A) (t : ℕ) :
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
        mul_nonneg ((h x hx).1 z hz) ((ih hz).1 y hy)
    · simp only [markovPow]
      rw [sum_comm]
      refine (sum_congr rfl fun z hz => ?_).trans (h x hx).2
      rw [← mul_sum, (ih hz).2, mul_one]

/-- Rows `ε`-close in `ℓ¹` give `t`-step laws `t ε`-close in `ℓ¹`. -/
theorem l1_markovPow_le (hP : Stoch A P) (hQ : Stoch A Q) {ε : ℝ}
    (hε : ∀ x ∈ A, ∑ y ∈ A, |P x y - Q x y| ≤ ε) {x : α} (hx : x ∈ A) (t : ℕ) :
    ∑ y ∈ A, |markovPow A P t x y - markovPow A Q t x y| ≤ t * ε := by
  induction t generalizing x with
  | zero => simp [markovPow]
  | succ t ih =>
    have hsplit : ∀ y, markovPow A P (t + 1) x y - markovPow A Q (t + 1) x y =
        ∑ z ∈ A, P x z * (markovPow A P t z y - markovPow A Q t z y) +
          ∑ z ∈ A, (P x z - Q x z) * markovPow A Q t z y := by
      intro y
      simp only [markovPow]
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by ring
    have hb : ∀ y ∈ A, |markovPow A P (t + 1) x y - markovPow A Q (t + 1) x y| ≤
        ∑ z ∈ A, P x z * |markovPow A P t z y - markovPow A Q t z y| +
          ∑ z ∈ A, |P x z - Q x z| * markovPow A Q t z y := by
      intro y hy
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z hz => ?_))
        rw [abs_mul, abs_of_nonneg ((hP x hx).1 z hz)]
      · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun z hz => ?_))
        rw [abs_mul, abs_of_nonneg ((hQ.pow hz t).1 y hy)]
    calc ∑ y ∈ A, |markovPow A P (t + 1) x y - markovPow A Q (t + 1) x y|
        ≤ ∑ y ∈ A, (∑ z ∈ A, P x z * |markovPow A P t z y - markovPow A Q t z y| +
            ∑ z ∈ A, |P x z - Q x z| * markovPow A Q t z y) := sum_le_sum hb
      _ = ∑ z ∈ A, P x z * ∑ y ∈ A, |markovPow A P t z y - markovPow A Q t z y| +
            ∑ z ∈ A, |P x z - Q x z| * ∑ y ∈ A, markovPow A Q t z y := by
          rw [sum_add_distrib, sum_comm, sum_comm (s := A) (t := A)
            (f := fun y z => |P x z - Q x z| * markovPow A Q t z y)]
          simp_rw [mul_sum]
      _ ≤ ∑ z ∈ A, P x z * (t * ε) + ∑ z ∈ A, |P x z - Q x z| * 1 := by
          refine add_le_add (sum_le_sum fun z hz => ?_) (le_of_eq (sum_congr rfl fun z hz => ?_))
          · exact mul_le_mul_of_nonneg_left (ih hz) ((hP x hx).1 z hz)
          · rw [(hQ.pow hz t).2]
      _ ≤ (t + 1 : ℕ) * ε := by
          rw [← sum_mul, (hP x hx).2, one_mul]
          simp only [mul_one]
          push_cast
          linarith [hε x hx]

/-- A kernel that does not leave `B ⊆ A` has the same powers on `B` and on `A`. -/
theorem markovPow_restrict {B : Finset α} (hBA : B ⊆ A)
    (hzero : ∀ x ∈ B, ∀ y ∈ A, y ∉ B → P x y = 0) {x : α} (hx : x ∈ B) (t : ℕ)
    {y : α} (hy : y ∈ A) :
    markovPow A P t x y = if y ∈ B then markovPow B P t x y else 0 := by
  induction t generalizing x with
  | zero =>
    simp only [markovPow]
    by_cases hyB : y ∈ B
    · rw [if_pos hyB]
    · rw [if_neg hyB, if_neg]
      rintro rfl
      exact hyB hx
  | succ t ih =>
    have e : markovPow A P (t + 1) x y = ∑ z ∈ B, P x z * markovPow A P t z y := by
      simp only [markovPow]
      refine (sum_subset hBA fun z hzA hzB => ?_).symm
      rw [hzero x hx z hzA hzB, zero_mul]
    rw [e, sum_congr rfl fun z hz => by rw [ih hz]]
    by_cases hyB : y ∈ B
    · simp only [if_pos hyB, markovPow]
    · simp [hyB]

end Perturb

end Potts.Sampling
