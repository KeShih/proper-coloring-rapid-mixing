import Endpoint.HistoryLossMoment
import Endpoint.OrderProjection

/-! # Rejection cost under the posterior history law -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {n : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (F : (V → C) → ℝ)

/-- Jensen's inequality on a single ordered history, including zero-weight branches. -/
theorem history_spread_le (h : Record S V C n) :
    A.ord d j h * (A.endFrame d j h).spread (A.endMean d j F h) ≤
      finE A.space (fun σ => A.joint d j h σ * F σ ^ 2) := by
  unfold spread
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (A.ord_nonneg d j h)).trans ?_
  simp only [ord,joint,mul_assoc,finE_smul]
  exact mul_le_mul_of_nonneg_left (A.branch_second_le d F (schedule j h) h.2)
    (Endpoint.Order.tuple_nonneg S n)

/-- Summing the single-history estimate restores the conditional probability
of the event under the initial coloring. -/
theorem event_spread_le (R : Finset (Record S V C n)) :
    (∑ h ∈ R, A.ord d j h * (A.endFrame d j h).spread (A.endMean d j F h)) ≤
      finE A.space (fun σ => (∑ h ∈ R, A.joint d j h σ) * F σ ^ 2) := by
  refine (sum_le_sum fun h _ => A.history_spread_le d j F h).trans_eq ?_
  unfold finE
  rw [← sum_div,sum_comm]
  simp only [sum_mul]

/-- Rejected histories cost the initial squared mass of exceptional
colorings plus the conditional rejection bound on the remaining colorings. -/
theorem rejection_variance (bad : (V → C) → Prop) [DecidablePred bad]
    (accepted : Record S V C n → Prop) [DecidablePred accepted]
    (ht : n ≤ Fintype.card S) {ε : ℝ} (hε : 0 ≤ ε)
    (hrej : ∀ σ ∈ A.space, ¬ bad σ →
      (∑ h : Record S V C n with ¬ accepted h, A.joint d j h σ) ≤ ε) :
    A.varianceSeq d j F n ≤
      (∑ h : Record S V C n with accepted h,
        A.ord d j h * (A.endFrame d j h).spread (A.endMean d j F h)) +
        (finE A.space (Order.exception bad F) + ε * finNormSq A.space F) := by
  let R := univ.filter (fun h : Record S V C n => ¬ accepted h)
  unfold varianceSeq ordered
  rw [← sum_filter_add_sum_filter_not univ accepted]
  refine add_le_add le_rfl ((A.event_spread_le d j F R).trans ?_)
  have he : finNormSq A.space F = finE A.space (fun σ => F σ ^ 2) := by
    simp only [finNormSq,finInner,sq]
  rw [he,← finE_smul,← finE_add]
  refine finE_mono A.space fun σ hσ => ?_
  by_cases hb : bad σ
  · have hR : ∑ h ∈ R, A.joint d j h σ ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ R)
        (fun h _ _ => A.joint_nonneg d j h σ)).trans_eq (A.joint_sum d j ht hσ)
    rw [Order.exception,if_pos hb]
    exact (mul_le_of_le_one_left (sq_nonneg _) hR).trans
      (le_add_of_nonneg_right (mul_nonneg hε (sq_nonneg _)))
  · rw [Order.exception,if_neg hb,zero_add]
    exact mul_le_mul_of_nonneg_right (hrej σ hσ hb) (sq_nonneg _)

end Endpoint.History.Frame
