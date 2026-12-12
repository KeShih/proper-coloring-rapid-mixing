import Endpoint.ForestApplications

/-! # A polynomial bound for the final unpinned vertices -/

open ColoringFiveQuarters Endpoint.Pinning Finset

namespace Endpoint.Slack

universe u

theorem base {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q k : ℕ}
    (hdeg : ∀ i, G.degree i + 2 ≤ q) (s : Finset W) (hs : s.card ≤ k)
    {σ : W → ℕ} (hσ : σ ∈ Ω G (unifList q)) (f : (W → ℕ) → ℝ) :
    finVar (pinned G (unifList q) s σ) f ≤
      ∑ i ∈ s, (((Fintype.card W : ℝ) + 1) ^ (k+1)) *
        finNormSq (pinned G (unifList q) s σ) (Qv G (unifList q) i f) := by
  have hSI := ordinary_tree_bound.hereditarySI W G q hdeg
  refine (weighted_variance_of_hereditarySI hSI (pot_deletionBound G) s hσ f).trans ?_
  have hn : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_pos (α := W)
  have hp : pot G s ≤ ((Fintype.card W : ℝ) + 1) ^ (k+1) := by
    calc
      pot G s ≤ ∑ _i ∈ s, (2 : ℝ) ^ k := by
        exact sum_le_sum fun i _ =>
          pow_le_pow_right₀ (by norm_num) ((card_filter_le s (G.Adj i)).trans hs)
      _ = s.card * (2 : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card W : ℝ) + 1) * ((Fintype.card W : ℝ) + 1) ^ k := by
        have hcard : (s.card : ℝ) ≤ Fintype.card W := by exact_mod_cast card_le_univ s
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
          (by positivity) (by positivity)
      _ = _ := (pow_succ' _ _).symm
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right hp (finNormSq_nonneg _ _)

end Endpoint.Slack
