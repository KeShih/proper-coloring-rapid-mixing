import Endpoint.ThinningMomentBound

/-! # Truncating by mask size without moving the center -/

open Finset

noncomputable section
namespace Endpoint.Thinning.Moments

variable {V : Type*} [DecidableEq V] {s : Finset V} {r L q : ℝ} {f : Finset V → ℝ}

theorem truncated (hr : 0 < r) (hr' : r ≤ 1) (hL : 0 ≤ L) (hl : Lip s f L)
    (hq : 1 ≤ q) (hs : s.card ≤ q) (h0 : 0 ≤ avg s r f) (hm : avg s r f ≤ q)
    (k : ℕ) :
    avg s r (fun R => |(if R.card ≤ 2*r*q then f R else 0) - avg s r f|^(2*k)) ≤
      (factor L k + (1/r)^(2*k) * factor 1 k) * q^k := by
  let g := fun R : Finset V => (R.card : ℝ)
  have hq' := zero_le_one.trans hq
  calc
    _ ≤ avg s r (fun R => (f R - avg s r f)^(2*k) +
        (1/r)^(2*k) * (g R - avg s r g)^(2*k)) := by
      refine avg_mono hr.le hr' ?_
      intro R _
      split
      · rw [(even_two_mul k).pow_abs]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((even_two_mul k).pow_nonneg _))
      · rename_i h
        rw [zero_sub, abs_neg, abs_of_nonneg h0, ← mul_pow]
        apply le_add_of_nonneg_of_le ((even_two_mul k).pow_nonneg _)
        apply pow_le_pow_left₀ h0
        rw [one_div,inv_mul_eq_div]
        apply (le_div_iff₀ hr).mpr
        unfold g
        rw [avg_card]
        linarith only [not_le.mp h, mul_le_mul_of_nonneg_left hs hr.le,
          mul_le_mul_of_nonneg_right hm hr.le]
    _ = moment s r f k + (1/r)^(2*k) * moment s r g k := by
      simp only [moment, avg, mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := by
      rw [add_mul,mul_assoc]
      exact add_le_add (bounded hr.le hr' hL hl hq hs k)
        (mul_le_mul_of_nonneg_left (bounded hr.le hr' zero_le_one (card_lip _) hq hs k)
          (by positivity))

end Endpoint.Thinning.Moments
