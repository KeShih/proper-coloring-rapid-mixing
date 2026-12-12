import Endpoint.Potential

/-! # Physical degree potential with a common offset in the rates -/

open Finset Endpoint.Pinning

namespace Endpoint.Slack

variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- A lower rate allowing up to d extra neighbors off the active set. -/
noncomputable def r (s : Finset W) (d : ℕ) (i : W) : ℝ :=
  2 / ((liveDeg G s i : ℝ) + d + 2)

/-- Pinning removes one term and halves the term of each remaining neighbor. -/
private lemma pot_drop {s : Finset W} {i : W} (hi : i ∈ s) :
    pot G s - pot G (s.erase i) =
      (2 : ℝ) ^ liveDeg G s i + (∑ j ∈ s with G.Adj i j, (2 : ℝ) ^ liveDeg G s j) / 2 := by
  have hf : s.filter (G.Adj i) = (s.erase i).filter (G.Adj i) := by
    rw [filter_erase, erase_eq_of_notMem (by simp)]
  unfold pot
  rw [← sum_erase_add s (fun j => (2 : ℝ) ^ liveDeg G s j) hi,
    add_comm, add_sub_assoc, ← sum_sub_distrib, hf, sum_filter, sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold liveDeg
  rw [filter_erase]
  by_cases hij : G.Adj i j
  · have hmem : i ∈ s.filter (G.Adj j) := mem_filter.mpr ⟨hi, hij.symm⟩
    rw [if_pos hij, ← card_erase_add_one hmem, pow_succ]
    ring
  · have hnot : i ∉ s.filter (G.Adj j) := fun h => hij (mem_filter.mp h).2.symm
    rw [if_neg hij, erase_eq_of_notMem hnot, sub_self, zero_div]

omit [DecidableEq W] in
private lemma sum_edges_nonneg (s : Finset W) (f : W → W → ℝ)
    (hf : ∀ i j, 0 ≤ f i j + f j i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s with G.Adj i j, f i j := by
  have hswap : (∑ i ∈ s, ∑ j ∈ s with G.Adj i j, f i j) =
      ∑ i ∈ s, ∑ j ∈ s with G.Adj i j, f j i := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [G.adj_comm j i]
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s with G.Adj i j, (f i j + f j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hf i j
  simp only [sum_add_distrib] at h
  linarith

omit [DecidableEq W] in
lemma r_antitone {s : Finset W} (d : ℕ) {i j : W}
    (h : liveDeg G s i ≤ liveDeg G s j) : r G s d j ≤ r G s d i := by
  unfold r
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact add_le_add_left (add_le_add_left (Nat.cast_le.mpr h) _) _

/-- The offset costs exactly d/2 times the sum of the rate-weighted site
potentials before the nonnegative edge correction. -/
theorem offset_step (s : Finset W) (d : ℕ) :
    ∑ i ∈ s, r G s d i * pot G (s.erase i) ≤ ((∑ i ∈ s, r G s d i) - 1) * pot G s +
      (d : ℝ) / 2 * (∑ i ∈ s, r G s d i * (2 : ℝ) ^ liveDeg G s i) := by
  let f (i j : W) := r G s d i / 2 * ((2 : ℝ) ^ liveDeg G s j - 2 ^ liveDeg G s i)
  have hpair (i j : W) : 0 ≤ f i j + f j i := by
    have hprod : 0 ≤ (r G s d i - r G s d j) *
        ((2 : ℝ) ^ liveDeg G s j - 2 ^ liveDeg G s i) := by
      rcases le_total (liveDeg G s i) (liveDeg G s j) with h | h
      · exact mul_nonneg (sub_nonneg.mpr (r_antitone G d h))
          (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (r_antitone G d h))
          (sub_nonpos.mpr (pow_le_pow_right₀ (by norm_num) h))
    unfold f
    linarith
  have hdrop (i : W) (hi : i ∈ s) :
      r G s d i * (pot G s - pot G (s.erase i)) - (2 : ℝ) ^ liveDeg G s i +
        (d : ℝ) / 2 * (r G s d i * (2 : ℝ) ^ liveDeg G s i) =
        ∑ j ∈ s with G.Adj i j, f i j := by
    have hr : r G s d i * ((liveDeg G s i : ℝ) + d + 2) = 2 :=
      div_mul_cancel₀ _ (by positivity)
    unfold f
    rw [pot_drop G hi, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← show liveDeg G s i = (s.filter (G.Adj i)).card from rfl]
    linear_combination (2 : ℝ) ^ liveDeg G s i / 2 * hr
  have h := sum_edges_nonneg G s f hpair
  rw [← sum_congr rfl hdrop, sum_add_distrib, ← mul_sum] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  unfold pot at *
  linarith

end Endpoint.Slack
