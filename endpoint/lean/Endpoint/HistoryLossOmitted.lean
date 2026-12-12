import Endpoint.HistoryLossMoment
import Endpoint.OrderMarkedTail

/-! # Report variance on excluded schedules -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (F : (V → C) → ℝ)

/-- A schedule restriction is independent of the initial coloring. Sum out
all its reports before bounding the retained second moment. -/
theorem selectedSum_schedule_le (ht : t < Fintype.card S) (keep : (Fin t ↪ S) → Prop)
    [DecidablePred keep] :
    A.selectedSum d j F (fun h : Record S V C t => ¬ keep h.1) / ((Fintype.card S : ℝ) - t) ≤
      (∑ u : Fin t ↪ S, if keep u then 0 else tupleWeight S t) * A.moment F := by
  have hpos : 0 < (Fintype.card S : ℝ) - t := sub_pos.mpr (by exact_mod_cast ht)
  apply (div_le_iff₀ hpos).mpr
  rw [mul_comm _ ((Fintype.card S : ℝ) - t)]
  let B (h : Record S V C t) := if ¬ keep h.1 then A.ord d j h else 0
  calc
    _ ≤ ∑ h : Record S V C t, ∑ _ : Free h, B h *
        (A.endFrame d j h).moment (A.endMean d j F h) := by
      unfold selectedSum
      refine sum_le_sum fun h _ => sum_le_sum fun i _ => ?_
      by_cases hk : keep h.1
      · simp [B,hk]
      · simp only [B,hk,not_false_eq_true,if_true]
        exact mul_le_mul_of_nonneg_left
          ((A.endFrame d j h).reportLoss_le d (A.endMean d j F h) (j i.val)) (A.ord_nonneg d j h)
    _ = ((Fintype.card S : ℝ) - t) * ∑ h : Record S V C t, B h *
        (A.endFrame d j h).moment (A.endMean d j F h) := by
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_const,card_univ,free_card,nsmul_eq_mul,Nat.cast_sub ht.le]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_le_sum fun u _ => ?_
      by_cases hk : keep u
      · simp [B,hk]
      · simp only [B,hk,not_false_eq_true,if_true,if_false]
        refine le_trans (b := tupleWeight S t * A.retained d F (j ∘ u)) ?_
          (mul_le_mul_of_nonneg_left (A.retained_le d F _) (tuple_nonneg _ _))
        rw [retained,mul_sum]
        exact le_of_eq (sum_congr rfl fun y _ => mul_assoc _ _ _)

variable [DecidableEq S]

theorem omitted_le (ht : t < Fintype.card S) {q : ℕ} (hq : ∀ v, A.graph.degree v ≤ q)
    {a : ℝ} (ha : 0 < a) (hshort : (t : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S) :
    A.selectedSum d j F (fun h : Record S V C t => ¬ Small A.graph j (a * q) (selected h.1)) /
        ((Fintype.card S : ℝ) - t) ≤
      Fintype.card V * Real.exp (-(q : ℝ)) * A.moment F := by
  refine (A.selectedSum_schedule_le d j F ht (fun u => Small A.graph j (a * q) (selected u))).trans ?_
  exact mul_le_mul_of_nonneg_right (schedule_tail A.graph j hq ha ht.le hshort) (A.moment_nonneg F)

end Endpoint.History.Frame
