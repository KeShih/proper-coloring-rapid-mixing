import Mathlib

/-! Ported verbatim (imports and namespace adapted) from the user-supplied
`potts-lean-kernel-checkpoint.zip` (SHA-256 d321ebc1…ae35b), originally checked with
Lean 4.36.0 and Mathlib fc4f59e5; re-checked here with Lean 4.33.1. -/

/-!
Finite algebraic components for the paper freeze.
This file does not import or claim any end-to-end graph or Potts theorem.
-/

open scoped BigOperators
namespace Potts.Freeze

noncomputable section

def jEntry {α : Type*} [DecidableEq α] (a q : ℝ) (x y : α) : ℝ :=
  if x = y then (q - a + 1) / q else 1 / q

theorem fiber_mixture {α : Type*} [DecidableEq α] (a q : ℝ)
    (ha : a ≠ 0) (hq : q ≠ 0) (x y : α) :
    jEntry a q x y = (1 - a / q) * (if x = y then 1 else 0) + (a / q) * (1 / a) := by
  by_cases h : x = y <;> simp only [jEntry, h, ite_true, ite_false, mul_one, mul_zero, zero_add] <;>
    field_simp

theorem jerrum_off_diagonal (a q d : ℝ) (ha : 0 < a) (hq : 0 < q)
    (h : q - d ≤ a) :
    ((q - d) / q) * (1 / a) ≤ 1 / q := by
  have H : (q - d) / a ≤ 1 := (div_le_one ha).2 h
  calc
    ((q - d) / q) * (1 / a) = ((q - d) / a) * (1 / q) := by ring
    _ ≤ 1 * (1 / q) := mul_le_mul_of_nonneg_right H (one_div_nonneg.mpr hq.le)
    _ = 1 / q := one_mul _

theorem fiber_psd {α : Type*} [DecidableEq α] (S : Finset α)
    (a q : ℝ) (ha : 0 < a) (hq : 0 < q) (haq : a ≤ q) (f : α → ℝ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, f x * jEntry a q x y * f y := by
  have point (x y : α) :
      f x * jEntry a q x y * f y =
        (1 - a / q) * (if x = y then (f x)^2 else 0) +
        ((a / q) * (1 / a)) * (f x * f y) := by
    rw [fiber_mixture a q ha.ne' hq.ne']
    by_cases h : x = y
    · subst y
      simp only [ite_true, mul_one]
      ring
    · simp only [h, ite_false, mul_zero, zero_add]
      ring
  have diag (x : α) (hx : x ∈ S) :
      (∑ y ∈ S, if x = y then (f x)^2 else 0) = (f x)^2 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h
      exact (h hx).elim
  have hdiag : (∑ x ∈ S, ∑ y ∈ S, if x = y then (f x)^2 else 0) =
      ∑ x ∈ S, (f x)^2 := by
    exact Finset.sum_congr rfl diag
  have hprod : (∑ x ∈ S, ∑ y ∈ S, f x * f y) = (∑ x ∈ S, f x)^2 := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hrat : 0 ≤ a / q := div_nonneg ha.le hq.le
  have hcomp : 0 ≤ 1 - a / q := sub_nonneg.mpr ((div_le_one hq).2 haq)
  calc
    0 ≤ (1 - a / q) * (∑ x ∈ S, (f x)^2) +
         ((a / q) * (1 / a)) * (∑ x ∈ S, f x)^2 :=
      add_nonneg (mul_nonneg hcomp (Finset.sum_nonneg (fun x _ => sq_nonneg (f x))))
        (mul_nonneg (mul_nonneg hrat (one_div_nonneg.mpr ha.le)) (sq_nonneg _))
    _ = ∑ x ∈ S, ∑ y ∈ S, f x * jEntry a q x y * f y := by
      rw [← hdiag, ← hprod]
      simp only [point, Finset.sum_add_distrib, Finset.mul_sum]

def energy {α : Type*} (S : Finset α) (w : α → ℝ)
    (K : α → α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, (w x * K x y * (f x - f y)^2) / 2

theorem compare_energy {α : Type*} (S : Finset α) (w : α → ℝ)
    (M H : α → α → ℝ) (f : α → ℝ) (c : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hM : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c * H x y ≤ M x y) :
    c * energy S w H f ≤ energy S w M f := by
  unfold energy
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro x hx
  refine Finset.sum_le_sum ?_
  intro y hy
  by_cases h : x = y
  · subst y
    simp
  have hp : 0 ≤ w x * (f x - f y)^2 / 2 :=
    div_nonneg (mul_nonneg (hw x hx) (sq_nonneg _)) (by norm_num)
  calc
    c * (w x * H x y * (f x - f y)^2 / 2) =
        (c * H x y) * (w x * (f x - f y)^2 / 2) := by ring
    _ ≤ M x y * (w x * (f x - f y)^2 / 2) :=
      mul_le_mul_of_nonneg_right (hM x hx y hy h) hp
    _ = w x * M x y * (f x - f y)^2 / 2 := by ring

theorem retained_two_bit (P Q θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (θ * P + (1 - θ) * Q)^2 + (P + Q - (θ * P + (1 - θ) * Q))^2
      ≤ P^2 + Q^2 := by
  have hnonneg : 0 ≤ 2 * θ * (1 - θ) * (P - Q)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₀) (sub_nonneg.mpr h₁))
      (sq_nonneg _)
  apply sub_nonneg.mp
  calc
    P^2 + Q^2 - ((θ * P + (1 - θ) * Q)^2 +
           (P + Q - (θ * P + (1 - θ) * Q))^2) =
        2 * θ * (1 - θ) * (P - Q)^2 := by ring
    _ ≥ 0 := hnonneg


end
end Potts.Freeze

