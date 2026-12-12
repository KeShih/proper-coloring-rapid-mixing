import Endpoint.ForestTheorem

/-! # Uniform mixing for logarithmic maximum degree -/

open Finset ColoringFiveQuarters

namespace Endpoint

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q K : ℕ}

/-- The physical estimate at logarithmic degree works for lists of arbitrary size. -/
theorem log_degree_gap {L : V → Finset ℕ}
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    (hlog : ∀ v, (G.degree v : ℝ) ≤ K * Real.log ((Fintype.card V : ℝ) + 1)) :
    HasUnitRateGap G L (1 / (((Fintype.card V : ℝ) + 1) ^ (K + 1))) := by
  have hSI := Pinning.hereditarySI_of_pairBound hL
    (Pinning.pairBound_of_treeBound hL (list_tree_bound G L hL))
  have hp (i : V) : (2 : ℝ) ^ G.degree i ≤ ((Fintype.card V : ℝ) + 1) ^ K := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) htwo).trans (hlog i)
  have hsum : (∑ i : V, (2 : ℝ) ^ G.degree i) ≤ ((Fintype.card V : ℝ) + 1) ^ (K+1) := by
    calc
      _ ≤ ∑ _i : V, ((Fintype.card V : ℝ) + 1) ^ K := sum_le_sum fun i _ => hp i
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, pow_succ, mul_comm (Fintype.card V : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  intro f
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  have hE : 0 ≤ finInner (Ω G L) f (Lop G L f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  exact (Pinning.variance_of_hereditarySI hL hSI f).trans (mul_le_mul_of_nonneg_right hsum hE)

/-- The relaxation and mixing polynomial does not depend on the palette size. -/
theorem log_degree_mixing (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hlog : ∀ v, (G.degree v : ℝ) ≤ K * Real.log ((Fintype.card V : ℝ) + 1)) :
    guarantee G q (((Fintype.card V : ℝ) + 1) ^ (K + 4)) := by
  rcases le_or_gt q (2 * Fintype.card V) with hq | hq
  · have hL : ∀ v, G.degree v + 2 ≤ (unifList q v).card := by
      simpa only [unifList, card_range] using hdeg
    obtain ⟨v⟩ := ‹Nonempty V›
    have hq' : 0 < q := lt_of_lt_of_le (by omega) (hdeg v)
    exact guarantee_of_testBound (C := K+1) hq' hq (gap_testBound (log_degree_gap hL hlog))
  · exact (largePalette G q hq).mono (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by omega))

end Endpoint
