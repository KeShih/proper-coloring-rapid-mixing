import Endpoint.SlackOffset
import Endpoint.SlackChebyshev

/-! # Polynomial correction for a bounded number of extra neighbors -/

open Finset Endpoint.Pinning

namespace Endpoint.Slack

private lemma absorb_offset {m d a b R P U V : ℝ}
    (hm : 0 < m) (hd : 0 ≤ d) (ha : 0 ≤ a) (hP : 0 ≤ P)
    (hr : 4 ≤ 3 * R) (hstep : V ≤ (R - 1) * P + d / 2 * U)
    (hsum : m * U ≤ R * P) (hg : 2 * d * a ≤ m * (b - a)) :
    a * V ≤ (R - 1) * (b * P) := by
  have hR : 0 ≤ R - 1 := by linarith
  apply (mul_le_mul_iff_of_pos_left hm).mp
  linear_combination m * a * hstep + d / 2 * a * hsum +
    d / 2 * a * P * hr + (R - 1) * P * hg

variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

omit [DecidableEq W] in
private lemma rate_sum (s : Finset W) (d : ℕ) (hs : 2 * (d + 1) ≤ s.card) :
    4 ≤ 3 * ∑ i ∈ s, r G s d i := by
  have hc : 2 * ((d : ℝ) + 1) ≤ s.card := by exact_mod_cast hs
  have h (i) (hi : i ∈ s) : 2 / ((s.card : ℝ) + d + 1) ≤ r G s d i := by
    have hlt : liveDeg G s i < s.card := by
      apply card_lt_card
      exact ⟨filter_subset _ _, fun e => (mem_filter.mp (e hi)).2.ne rfl⟩
    have hle : (liveDeg G s i : ℝ) + 1 ≤ s.card := by exact_mod_cast hlt
    unfold r
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have hsum := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 3))
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- Multiplying the degree potential by the power m^(2d) absorbs the loss
from d extra neighbors once m is at least twice d+1. -/
theorem offset_bound (s : Finset W) (d : ℕ) (hs : 2 * (d + 1) ≤ s.card) :
    1 < (∑ i ∈ s, r G s d i) ∧
    (∑ i ∈ s, r G s d i * (((s.erase i).card : ℝ) ^ (2*d) * pot G (s.erase i))) ≤
      ((∑ i ∈ s, r G s d i) - 1) * ((s.card : ℝ) ^ (2*d) * pot G s) := by
  have hr := rate_sum G s d hs
  have hm : 0 < s.card := by omega
  have hs' := anti_sum s (r G s d) (fun i => (2 : ℝ) ^ liveDeg G s i) (by
    intro i _ j _
    rcases le_total (liveDeg G s i) (liveDeg G s j) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (r_antitone G d h))
        (sub_nonpos.mpr (pow_le_pow_right₀ (by norm_num) h))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (r_antitone G d h))
        (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) h)))
  have hp : 0 ≤ pot G s := sum_nonneg fun _ _ => by positivity
  refine ⟨by linarith, le_trans (le_of_eq ?_) (absorb_offset (Nat.cast_pos.mpr hm)
    (Nat.cast_nonneg d) (by positivity) hp hr (offset_step G s d) hs' (growth s.card d hm))⟩
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [card_erase_of_mem hi, mul_left_comm]

end Endpoint.Slack
