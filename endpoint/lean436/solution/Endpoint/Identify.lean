import Endpoint.Walsh

/-! # Pinning and identifying coordinates of a Walsh cube

An extra coordinate is indexed by the new point of an option type. Both the
unrestricted and the restricted functions use counting measure. Thus one
restriction contributes a factor of √2 to the coefficient comparison.
-/

open Finset Endpoint.Forest Endpoint.Walsh

namespace Endpoint.Identify

noncomputable section

variable {I : Type*}

/-- Append a distinguished sign to a configuration or a mask. -/
def bit (b : Bool) (x : I → Bool) (i : Option I) : Bool := i.elim b x

def rest (x : Option I → Bool) (i : I) : Bool := x (some i)

def pin (b : Bool) (f : (Option I → Bool) → ℝ) (x : I → Bool) : ℝ := f (bit b x)

/-- Set the first two coordinates equal, retaining their common value. -/
def diagonal (f : (Option (Option I) → Bool) → ℝ) (x : Option I → Bool) : ℝ :=
  f (bit (x none) x)

def swap (f : (Option (Option I) → Bool) → ℝ) (x : Option (Option I) → Bool) : ℝ :=
  f (bit (x (some none)) (bit (x none) (rest (rest x))))

def split : (Option I → Bool) ≃ Bool × (I → Bool) where
  toFun x := (x none, rest x)
  invFun p := bit p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := rfl

variable [Fintype I] [DecidableEq I]

theorem sum_bit (g : (Option I → Bool) → ℝ) :
    ∑ x, g x = ∑ x : I → Bool, (g (bit false x) + g (bit true x)) := by
  rw [← Equiv.sum_comp split.symm g, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_add_distrib, add_comm]
  rfl

theorem row_bit (b a : Bool) (T x : I → Bool) :
    row (bit b T) (bit a x) = sign b a * row T x / Real.sqrt 2 := by
  have hc := Fintype.card_congr (split (I := I))
  rw [Fintype.card_prod, Fintype.card_bool] at hc
  unfold row
  rw [Fintype.prod_option, hc, Nat.cast_mul, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [bit, Option.elim_some, Option.elim_none]
  ring

theorem coeff_bit (f : (Option I → Bool) → ℝ) (b : Bool) (T : I → Bool) :
    coeff row f (bit b T) =
      (coeff row (pin false f) T + sign b true * coeff row (pin true f) T) / Real.sqrt 2 := by
  unfold coeff
  rw [sum_bit, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [row_bit, row_bit, show sign b false = 1 by simp [sign]]
  unfold pin
  ring

private theorem sqrt_two : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- For a fixed orientation the odd coefficient acquires the chosen sign. -/
theorem coeff_pin (f : (Option I → Bool) → ℝ) (b : Bool) (T : I → Bool) :
    Real.sqrt 2 * coeff row (pin b f) T =
      coeff row f (bit false T) + sign true b * coeff row f (bit true T) := by
  rw [coeff_bit, coeff_bit]
  cases b <;> norm_num [sign] <;> field_simp <;> rw [sqrt_two] <;> ring

/-- Equal signs identify the two unmarked and doubly marked modes, and
also the two singly marked modes. -/
theorem coeff_diagonal (f : (Option (Option I) → Bool) → ℝ) (b : Bool) (T : I → Bool) :
    Real.sqrt 2 * coeff row (diagonal f) (bit b T) =
      coeff row f (bit false (bit b T)) + coeff row f (bit true (bit (!b) T)) := by
  have hd (a : Bool) : pin a (diagonal f) = pin a (pin a f) := rfl
  rw [coeff_bit, coeff_bit f, coeff_bit f, hd, hd]
  simp only [coeff_bit]
  cases b <;> norm_num [sign] <;> field_simp <;> rw [sqrt_two] <;> ring

theorem coeff_swap (f : (Option (Option I) → Bool) → ℝ) (a b : Bool) (T : I → Bool) :
    coeff row (swap f) (bit a (bit b T)) = coeff row f (bit b (bit a T)) := by
  have h (i j : Bool) : pin i (pin j (swap f)) = pin j (pin i f) := rfl
  simp only [coeff_bit, h]
  ring

/-- Adding a component of mass s changes the multiplier only when marked. -/
def extendRate (s : ℝ) (ρ : (I → Bool) → ℝ) (T : Option I → Bool) : ℝ :=
  if T none then max (ρ (rest T)) s⁻¹ else ρ (rest T)

/-- The operator on functions in state coordinates, with a given multiplier
for each Walsh mask. The rate of the empty mask can be zero. -/
def action (ρ : (I → Bool) → ℝ) (f : (I → Bool) → ℝ) : (I → Bool) → ℝ :=
  total row (fun T => ρ T * coeff row f T)

/-- Counting-measure sum of squared currents assigned to the new bit. -/
def winning (s : ℝ) (ρ : (I → Bool) → ℝ) (f : (Option I → Bool) → ℝ) : ℝ :=
  ∑ T, win s (ρ T) (coeff row f (bit true T))

theorem coeff_action (ρ f : (I → Bool) → ℝ) (T : I → Bool) :
    coeff row (action ρ f) T = ρ T * coeff row f T := by
  have h (g : (I → Bool) → ℝ) : coeff row g = total row g := by
    funext x
    exact sum_congr rfl fun t _ => by rw [row_comm]
  let g := fun t => ρ t * coeff row f t
  change coeff row (total row g) T = g T
  rw [h, ← h g, inversion]

theorem coeff_sub (f g : (I → Bool) → ℝ) (T : I → Bool) :
    coeff row (fun x => f x - g x) T = coeff row f T - coeff row g T := by
  simp only [coeff, mul_sub, sum_sub_distrib]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem extendRate_false (s : ℝ) (ρ : (I → Bool) → ℝ) (T : I → Bool) :
    extendRate s ρ (bit false T) = ρ T := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem extendRate_true (s : ℝ) (ρ : (I → Bool) → ℝ) (T : I → Bool) :
    extendRate s ρ (bit true T) = max (ρ T) s⁻¹ := rfl

/-- Restricting to either one of the two orientations costs at most half
the current assigned to that bit, with the other coordinates unrestricted. -/
theorem pin_one (s : ℝ) {ρ : (I → Bool) → ℝ} (hρ : ∀ T, 0 ≤ ρ T)
    (f : (Option I → Bool) → ℝ) (b : Bool) :
    2 * (∑ x, (pin b (action (extendRate s ρ) f) x - action ρ (pin b f) x) ^ 2) ≤
      winning s ρ f := by
  let d := fun x => pin b (action (extendRate s ρ) f) x - action ρ (pin b f) x
  rw [parseval d, mul_sum]
  refine sum_le_sum fun T _ => ?_
  have hd : Real.sqrt 2 * coeff row d T =
      sign true b * (max (ρ T) s⁻¹ * coeff row f (bit true T) -
        ρ T * coeff row f (bit true T)) := by
    unfold d
    rw [coeff_sub, mul_sub, coeff_pin, coeff_action, coeff_action, coeff_action,
      extendRate_true, extendRate_false, mul_left_comm (Real.sqrt 2) (ρ T), coeff_pin]
    ring
  rw [← sqrt_two, ← mul_pow, hd, mul_pow,
    show (sign true b) ^ 2 = 1 by cases b <;> norm_num [sign], one_mul]
  exact pinning (hρ T) _

/-- The two orientations together cost at most the full winning current. -/
theorem pin_both (s : ℝ) {ρ : (I → Bool) → ℝ} (hρ : ∀ T, 0 ≤ ρ T)
    (f : (Option I → Bool) → ℝ) :
    (∑ x, (action (extendRate s ρ) f x - action ρ (pin (x none) f) (rest x)) ^ 2) ≤
      winning s ρ f := by
  rw [sum_bit, sum_add_distrib]
  change (∑ x, (pin false (action (extendRate s ρ) f) x - action ρ (pin false f) x) ^ 2) +
    (∑ x, (pin true (action (extendRate s ρ) f) x - action ρ (pin true f) x) ^ 2) ≤ _
  linarith only [pin_one s hρ f false, pin_one s hρ f true]

/-- When the first component is lighter, it alone can win a mode marking
both distinguished bits. -/
theorem winning_pair {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ρ : (I → Bool) → ℝ) (f : (Option (Option I) → Bool) → ℝ) :
    winning s (extendRate t ρ) f + winning t (extendRate s ρ) (swap f) =
      ∑ T, (win s (ρ T) (coeff row f (bit true (bit true T))) +
        win s (ρ T) (coeff row f (bit true (bit false T))) +
        win t (ρ T) (coeff row f (bit false (bit true T)))) := by
  unfold winning
  rw [sum_bit, sum_bit, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  have h := inv_strictAnti₀ hs hst
  simp only [coeff_swap, extendRate_true, extendRate_false, win, max_lt_iff, h,
    not_lt.mpr h.le, and_true, and_false, if_false, add_zero]
  exact congrArg (· + _) (add_comm _ _)

/-- Difference between applying the original operator before restriction
and applying the merged operator after restriction. -/
def difference (s t : ℝ) (ρ : (I → Bool) → ℝ) (f : (Option (Option I) → Bool) → ℝ)
    (x : Option I → Bool) : ℝ :=
  diagonal (action (extendRate s (extendRate t ρ)) f) x -
    action (extendRate (s + t) ρ) (diagonal f) x

theorem coeff_difference_even {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ρ : (I → Bool) → ℝ) (f : (Option (Option I) → Bool) → ℝ) (T : I → Bool) :
    Real.sqrt 2 * coeff row (difference s t ρ f) (bit false T) =
      max (ρ T) s⁻¹ * coeff row f (bit true (bit true T)) -
        ρ T * coeff row f (bit true (bit true T)) := by
  unfold difference
  rw [coeff_sub, mul_sub, coeff_diagonal, coeff_action, coeff_action, coeff_action,
    mul_left_comm (Real.sqrt 2) (extendRate (s + t) ρ _), coeff_diagonal]
  simp only [Bool.not_false, extendRate_false, extendRate_true, max_assoc,
    max_eq_right (inv_anti₀ hs hst)]
  ring

theorem coeff_difference_odd (s t : ℝ) (ρ : (I → Bool) → ℝ)
    (f : (Option (Option I) → Bool) → ℝ) (T : I → Bool) :
    Real.sqrt 2 * coeff row (difference s t ρ f) (bit true T) =
      max (ρ T) s⁻¹ * coeff row f (bit true (bit false T)) +
      max (ρ T) t⁻¹ * coeff row f (bit false (bit true T)) -
      max (ρ T) (s + t)⁻¹ * (coeff row f (bit true (bit false T)) +
        coeff row f (bit false (bit true T))) := by
  unfold difference
  rw [coeff_sub, mul_sub, coeff_diagonal, coeff_action, coeff_action, coeff_action,
    mul_left_comm (Real.sqrt 2) (extendRate (s + t) ρ _), coeff_diagonal]
  simp only [Bool.not_true, extendRate_false, extendRate_true]
  ring

private theorem win_scale (s ρ u : ℝ) :
    2 * win s ρ u = win s ρ (Real.sqrt 2 * u) := by
  unfold win
  split
  · rw [mul_left_comm s⁻¹ (Real.sqrt 2), mul_pow (Real.sqrt 2), sqrt_two]
  · exact mul_zero _

/-- Identifying two active components on a whole cube. The two terms on
the left are twice the merged winning current and twice the squared norm
of the discrepancy on the equal half, both in counting measure. -/
theorem signs {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {ρ : (I → Bool) → ℝ} (hρ : ∀ T, 0 ≤ ρ T)
    (f : (Option (Option I) → Bool) → ℝ) :
    2 * winning (s + t) ρ (diagonal f) +
      2 * (∑ x, (difference s t ρ f x) ^ 2) ≤
        winning s (extendRate t ρ) f + winning t (extendRate s ρ) (swap f) := by
  rw [winning_pair hs hst, parseval (difference s t ρ f), sum_bit, add_comm]
  unfold winning
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [mul_add, win_scale, coeff_diagonal, Bool.not_true]
  have sqscale (x : ℝ) : 2 * x ^ 2 = (Real.sqrt 2 * x) ^ 2 := by rw [mul_pow, sqrt_two]
  rw [sqscale, sqscale, coeff_difference_even hs hst.le, coeff_difference_odd,
    add_comm (coeff row f (bit false (bit true T)))]
  exact two_bit hs hst.le (hρ T) _ _ _

end

end Endpoint.Identify
