import Endpoint.SlackOffset
import Endpoint.Slack

/-! # Deletion while keeping a fixed set of extra vertices -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Slack

universe u

variable {W : Type u} [Fintype W] [DecidableEq W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q d : ℕ} {s U : Finset W}

omit [Fintype W] in
theorem r_le_rate (hu : U.card ≤ d) (i : W) :
    r G s d i ≤ rate G (s ∪ U) i := by
  have h : liveDeg G (s ∪ U) i ≤ liveDeg G s i + d := by
    unfold liveDeg
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_filter_le U (G.Adj i)).trans hu) _)
  unfold r rate
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right h 2)

lemma offset_si (hSI : HereditarySI G (unifList q)) (hu : U.card ≤ d)
    {σ : W → ℕ} (hσ : σ ∈ Ω G (unifList q)) (s : Finset W) (f : (W → ℕ) → ℝ) :
    let T := pinned G (unifList q) (s ∪ U) σ
    ∑ i ∈ s, r G s d i * finVar T (given T (fun x => x i) f) ≤ finVar T f := by
  refine le_trans ?_ (hSI (s ∪ U) σ hσ f)
  refine le_trans (sum_le_sum (s := s) (fun i _ =>
    mul_le_mul_of_nonneg_right (r_le_rate (G := G) (s := s) hu i) (finVar_nonneg _ _))) ?_
  exact sum_le_sum_of_subset_of_nonneg subset_union_left
    fun j _ _ => mul_nonneg (rate_pos _ _ _).le (finVar_nonneg _ _)

omit [Fintype W] in
theorem offset_combine (hR : 1 < ∑ i ∈ s, r G s d i)
    (F : Finset W → ℝ) (hf : ∀ t, 0 ≤ F t)
    (hp : ∑ i ∈ s, r G s d i * F (s.erase i) ≤ ((∑ i ∈ s, r G s d i) - 1) * F s)
    (v : ℝ) (p e : W → ℝ) (he : ∀ j, 0 ≤ e j)
    (hsi : ∑ i ∈ s, r G s d i * p i ≤ v)
    (hi : ∀ i ∈ s, v - p i ≤ ∑ j ∈ (s ∪ U).erase i, F (s.erase i) * e j) :
    v ≤ ∑ j ∈ s ∪ U, F s * e j := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hR)
  calc
    _ ≤ ∑ i ∈ s, r G s d i * (v - p i) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
      exact sub_le_sub_left hsi _
    _ ≤ ∑ i ∈ s, r G s d i * ∑ j ∈ s ∪ U, F (s.erase i) * e j := by
      refine sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left ((hi i hi').trans ?_) ?_
      · exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun j _ _ => mul_nonneg (hf _) (he _)
      · unfold r
        positivity
    _ = (∑ i ∈ s, r G s d i * F (s.erase i)) * ∑ j ∈ s ∪ U, e j := by
      simp_rw [← mul_sum, ← mul_assoc, ← sum_mul]
    _ ≤ _ := by
      rw [← mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp (sum_nonneg fun j _ => he _)

end Endpoint.Slack
