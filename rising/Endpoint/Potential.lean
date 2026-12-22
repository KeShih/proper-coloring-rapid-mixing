import ColoringFiveQuarters.Defs

/-! # The degree potential for the physical single-site induction -/

open Finset

namespace Endpoint.Pinning

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree among the unpinned vertices. -/
def liveDeg (s : Finset V) (v : V) : ℕ :=
  (s.filter (G.Adj v)).card

/-- Graph-dependent weight in the variance inequality. -/
noncomputable def rate (s : Finset V) (v : V) : ℝ :=
  2 / ((liveDeg G s v : ℝ) + 2)

/-- The global potential from §5 of the physical gap appendix. -/
noncomputable def pot (s : Finset V) : ℝ :=
  ∑ i ∈ s, (2 : ℝ) ^ liveDeg G s i

omit [Fintype V] in
/-- Pinning removes one term and halves the term of each remaining neighbor. -/
private lemma pot_drop {s : Finset V} {i : V} (hi : i ∈ s) :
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

omit [Fintype V] [DecidableEq V] in
private lemma sum_edges_nonneg (s : Finset V) (f : V → V → ℝ)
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

omit [Fintype V] [DecidableEq V] in
private lemma rate_antitone {s : Finset V} {i j : V}
    (h : liveDeg G s i ≤ liveDeg G s j) : rate G s j ≤ rate G s i := by
  unfold rate
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr h) _

omit [Fintype V] in
/-- The weighted sum of the potential drops is at least the current potential. -/
lemma pot_step (s : Finset V) :
    ∑ i ∈ s, rate G s i * pot G (s.erase i) ≤ ((∑ i ∈ s, rate G s i) - 1) * pot G s := by
  let f (i j : V) := rate G s i / 2 * ((2 : ℝ) ^ liveDeg G s j - 2 ^ liveDeg G s i)
  have hpair (i j : V) : 0 ≤ f i j + f j i := by
    have hprod : 0 ≤ (rate G s i - rate G s j) *
        ((2 : ℝ) ^ liveDeg G s j - 2 ^ liveDeg G s i) := by
      rcases le_total (liveDeg G s i) (liveDeg G s j) with h | h
      · exact mul_nonneg (sub_nonneg.mpr (rate_antitone G h))
          (sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (rate_antitone G h))
          (sub_nonpos.mpr (pow_le_pow_right₀ (by norm_num) h))
    unfold f
    linarith
  have hdrop (i : V) (hi : i ∈ s) :
      rate G s i * (pot G s - pot G (s.erase i)) - (2 : ℝ) ^ liveDeg G s i =
        ∑ j ∈ s with G.Adj i j, f i j := by
    have hr : rate G s i * ((liveDeg G s i : ℝ) + 2) = 2 :=
      div_mul_cancel₀ _ (by positivity)
    unfold f
    rw [pot_drop G hi, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← show liveDeg G s i = (s.filter (G.Adj i)).card from rfl]
    linear_combination (2 : ℝ) ^ liveDeg G s i / 2 * hr
  have h := sum_edges_nonneg G s f hpair
  rw [← sum_congr rfl hdrop] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
  unfold pot at *
  linarith

end Endpoint.Pinning
