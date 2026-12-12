import Endpoint.Pinning
import ColoringFiveQuarters.StarOperators

/-! # Weighted reversal of a single-site redraw -/

open Finset ColoringFiveQuarters

namespace Endpoint.TwoHop

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
  (v : V) (f : (V → C) → ℝ)

local notation "L" => (fun _ : V => P)

/-- Counting-measure version of the single-site variance identity. -/
theorem redraw_energy :
    (∑ x ∈ Ω G L, ∑ c ∈ avail G L x v,
      pInv G L x v * (f x - f (recolor x v c)) ^ 2) =
    2 * ∑ x ∈ Ω G L, (Qv G L v f x) ^ 2 := by
  rcases (Ω G L).eq_empty_or_nonempty with h | h
  · simp [h]
  have hpos : ((Ω G L).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  have he := sum_pInv_mul_pair_diff_eq G L v (fun _ => 1) (fun _ _ => rfl) f
  simp only [one_mul, finE, ← mul_div_assoc] at he
  exact (div_left_inj' hpos).mp he

private lemma weighted_square (a b w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1) :
    a ^ 2 * w ≤ 2 * (b ^ 2 * w) + 2 * (a - b) ^ 2 := by
  linarith only [mul_nonneg hw.1 (sq_nonneg (a - 2 * b)),
    mul_nonneg (sub_nonneg.mpr hw.2) (sq_nonneg (a - b))]

/-- For an arbitrary selection weight in the unit interval, reverse the
selected redraws and charge the squared differences to the full site energy. -/
theorem redraw_le (W : (V → C) → C → ℝ)
    (hW : ∀ x ∈ Ω G L, ∀ c ∈ avail G L x v, 0 ≤ W x c ∧ W x c ≤ 1) :
    (∑ x ∈ Ω G L, (f x) ^ 2 * ((∑ c ∈ avail G L x v, W x c) /
      ((avail G L x v).card : ℝ))) ≤
    2 * (∑ x ∈ Ω G L, (f x) ^ 2 * ((∑ c ∈ avail G L x v, W (recolor x v c) (x v)) /
      ((avail G L x v).card : ℝ))) + 4 * (∑ x ∈ Ω G L, (Qv G L v f x) ^ 2) := by
  have hrev := sum_avail_swap G L v
    (fun x c => pInv G L x v * (f (recolor x v c) ^ 2 * W x c))
  simp only [pInv_recolor_same, recolor_same, recolor_self] at hrev
  have he := redraw_energy G P v f
  have step :
      (∑ x ∈ Ω G L, ∑ c ∈ avail G L x v, pInv G L x v * (f x ^ 2 * W x c)) ≤
      2 * (∑ x ∈ Ω G L, ∑ c ∈ avail G L x v,
        pInv G L x v * (f (recolor x v c) ^ 2 * W x c)) +
      2 * (∑ x ∈ Ω G L, ∑ c ∈ avail G L x v,
        pInv G L x v * (f x - f (recolor x v c)) ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => sum_le_sum fun c hc => ?_
    apply (mul_le_mul_of_nonneg_left
      (weighted_square (f x) (f (recolor x v c)) _ (hW x hx c hc))
      (pInv_nonneg G L x v)).trans
    exact le_of_eq (by ring)
  rw [hrev, he, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at step
  simp only [← mul_sum] at step
  simpa only [pInv, availCard, one_div_mul_eq_div, mul_div_assoc] using step

end Endpoint.TwoHop
