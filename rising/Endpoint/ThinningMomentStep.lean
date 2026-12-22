import Endpoint.Thinning

/-! # Even powers under one Bernoulli coordinate -/

open Finset

noncomputable section
namespace Endpoint.Thinning.Moments

def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => 2 * coeff n + (n + 2 : ℝ)

lemma coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih => rw [coeff]; positivity

private theorem remainder (n : ℕ) {a h L M : ℝ} (hh : |h| ≤ L) (ha : |a| ≤ M)
    (hl : L ≤ M) :
    |(a+h)^(n+2) - a^(n+2) - (n+2 : ℝ) * a^(n+1) * h| ≤ coeff n * L^2 * M^n := by
  have hL : 0 ≤ L := (abs_nonneg _).trans hh
  have hM := hL.trans hl
  induction n with
  | zero =>
    have hsq : h ^ 2 ≤ L ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg h) hh 2
    simpa only [Nat.cast_zero, zero_add, one_mul, coeff, pow_zero, mul_one,
      show (a+h)^2 - a^2 - 2*a^1*h = h^2 by ring, abs_of_nonneg (sq_nonneg h)] using hsq
  | succ n ih =>
    let Y := (a+h)^(n+2) - a^(n+2) - (n+2 : ℝ) * a^(n+1) * h
    have hrec : (a+h)^(n.succ+2) - a^(n.succ+2) - (n.succ+2 : ℝ) * a^(n.succ+1) * h =
        Y * (a+h) + (n+2 : ℝ) * a^(n+1) * h^2 := by
      unfold Y
      simp only [Nat.succ_eq_add_one]
      push_cast
      ring
    rw [hrec]
    refine le_trans (abs_add_le _ _) ?_
    have hY := coeff_nonneg n
    have hu : |a+h| ≤ 2 * M := (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n+2:ℝ) by positivity),
      abs_pow, abs_pow]
    refine (add_le_add (mul_le_mul ih hu (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg a) ha _) (by positivity))
        (pow_le_pow_left₀ (abs_nonneg h) hh _) (by positivity) (by positivity))).trans_eq ?_
    rw [coeff]
    ring

private lemma max_pow (n : ℕ) {a L : ℝ} (hL : 0 ≤ L) :
    (max L |a|) ^ (2*n) ≤ L^(2*n) + a^(2*n) := by
  rw [← Even.pow_abs (even_two_mul n) a]
  rcases le_total L |a| with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

private theorem taylor (n : ℕ) {a h L : ℝ} (hh : |h| ≤ L) :
    (a+h)^(2*n+2) ≤ a^(2*n+2) + (2*n+2 : ℝ) * a^(2*n+1) * h +
      coeff (2*n) * L^2 * (L^(2*n) + a^(2*n)) := by
  have hL := (abs_nonneg _).trans hh
  have hc := coeff_nonneg (2*n)
  have h := (le_abs_self _).trans (remainder (2*n) hh (le_max_right L |a|) (le_max_left _ _))
  have he := h.trans (mul_le_mul_of_nonneg_left (max_pow n hL) (by positivity))
  push_cast at he
  linarith only [he]

theorem bernoulli (n : ℕ) {x y r L : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (h : |y-x| ≤ L) :
    let z := (1-r) * x + r * y
    (1-r) * x^(2*n+2) + r * y^(2*n+2) ≤
      z^(2*n+2) + coeff (2*n) * L^2 * (L^(2*n) + z^(2*n)) := by
  intro z
  have h1 := sub_nonneg.mpr hr'
  have hx : |x-z| ≤ L := by
    rw [show x-z = -(r*(y-x)) by unfold z; ring, abs_neg, abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans h
  have hy : |y-z| ≤ L := by
    rw [show y-z = (1-r)*(y-x) by unfold z; ring, abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h
  have htx := taylor (a := z) n hx
  have hty := taylor (a := z) n hy
  rw [add_sub_cancel] at htx hty
  have hz : (1-r)*(x-z) + r*(y-z) = 0 := by unfold z; ring
  linear_combination mul_le_mul_of_nonneg_left htx h1 + mul_le_mul_of_nonneg_left hty hr +
    ((2*n+2:ℝ) * z^(2*n+1)) * hz

end Endpoint.Thinning.Moments
