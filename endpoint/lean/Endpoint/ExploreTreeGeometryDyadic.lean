import Mathlib.Analysis.SpecificLimits.Normed

/-! # Dyadic tail in the incidence bound for undiscovered users -/

namespace Endpoint.Explore

open Finset Filter

/-- The contribution of the additive terms in the bin thresholds telescopes. -/
theorem dyadic_tail (l₀ n : ℕ) :
    (∑ ℓ ∈ Ico l₀ n, (1/2:ℝ)^ℓ * (ℓ + 1 : ℝ)) ≤
      (1/2:ℝ)^l₀ * (2*l₀ + 4) := by
  by_cases hn : l₀ ≤ n
  · let F (k : ℕ) := (1/2:ℝ)^k * (2*k + 4)
    calc
      _ = ∑ ℓ ∈ Ico l₀ n, (F ℓ - F (ℓ + 1)) := by
        refine sum_congr rfl fun ℓ _ => ?_
        simp only [F, pow_succ, Nat.cast_add, Nat.cast_one]
        ring
      _ = F l₀ - F n := by
        rw [sum_Ico_eq_sub _ hn, sum_range_sub', sum_range_sub']
        ring
      _ ≤ F l₀ := sub_le_self _ (by unfold F; positivity)
  · rw [Ico_eq_empty_of_le (le_of_not_ge hn), sum_empty]
    positivity

/-- Empty bins may be omitted and the upper cutoff may depend on the graph. -/
theorem dyadic_tail_finset (l₀ : ℕ) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, l₀ ≤ ℓ) :
    (∑ ℓ ∈ T, (1/2:ℝ)^ℓ * (ℓ + 1 : ℝ)) ≤
      (1/2:ℝ)^l₀ * (2*l₀ + 4) := by
  have hs : T ⊆ Ico l₀ (T.sup id + 1) := fun ℓ hℓ =>
    mem_Ico.mpr ⟨hT ℓ hℓ, Nat.lt_succ_of_le (le_sup (f := id) hℓ)⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (dyadic_tail l₀ _)

/-- Choose the large-incidence threshold as a dyadic power after fixing Q.
Every smaller boundary coefficient then gives the same incidence bound. -/
theorem exists_dyadic_cutoff (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ l₀ : ℕ, 0 < l₀ ∧ ∀ b : ℝ, b ≤ (1/2:ℝ)^l₀ →
      Q * (2*b + (1/2:ℝ)^l₀ * (2*l₀ + 4)) ≤ 0.01 := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have hm := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have h := ((hp.const_mul 6).add (hm.const_mul 2)).const_mul Q
  obtain ⟨l₀, hl, he⟩ := ((eventually_gt_atTop 0).and
    (h.eventually_lt_const (show Q * (6*0 + 2*0) < 0.01 by norm_num))).exists
  refine ⟨l₀, hl, fun b hb => ?_⟩
  apply le_trans _ he.le
  apply mul_le_mul_of_nonneg_left _ hQ
  linarith only [hb]

end Endpoint.Explore
