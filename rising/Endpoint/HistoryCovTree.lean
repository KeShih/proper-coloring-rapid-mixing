import Endpoint.HistoryCovSum
import Endpoint.OrderForest

/-! # Tree cost under the selected parent measure -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw Insertion

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

def childTree (k : Record S V C (t+1)) (H : (V → C) → ℝ) : ℝ :=
  finE (A.childSpace d j k) fun x => ∑ y ∈ A.orderTrees d j k x,
    (H y - H x) ^ 2 / (A.orderForest d j t).k k (Fin.last t) x y

def eventTree (h : Record S V C t) (i : Free h) (e : Event V C) (H : (V → C) → ℝ) :=
  A.childTree d j (snoc h i e) H

omit [DecidableEq S] in
theorem last_cost (ht : t < Fintype.card S) (k : {h : Record S V C (t+1) // A.marked d j h})
    (H : Scores S V C t) :
    (A.orderForest d j t).cost (A.markedPairing d j ht) (A.markedScore d j H)
      (Fin.last t) ((A.markedPairing d j ht).last k) =
    A.childTree d j k.val (lastScore H k.val) := by
  have hn : (A.childSpace d j k.val).Nonempty :=
    A.cov_space_nonempty d _ _ k.property.1.ne'
  have hl : (A.markedPairing d j ht).placed (A.markedScore d j H) (Fin.last t)
      ((A.markedPairing d j ht).last k) = lastScore H k.val :=
    (A.markedPairing d j ht).placed_put _ _ _
  have hk : (A.markedPairing d j ht).last k = k.val := Order.reorder_last _
  unfold Insertion.Forest.cost
  rw [hl, hk]
  change (A.childLaw d j k.val).mean _ = _
  rw [childLaw,padded_mean _ _ hn]
  rfl

theorem L_snoc (ht : t < Fintype.card S) (H : Scores S V C t) :
    (A.orderForest d j t).L (A.markedPairing d j ht) (A.markedScore d j H) =
    ∑ h : Record S V C t, A.ord d j h * ∑ i : Free h, ∑ e : Event V C,
      if A.marked d j (snoc h i e) then
        (A.endFrame d j h).eventMass (j i.val) e * A.eventTree d j h i e (H h i e) else 0 := by
  refine Eq.trans ?_ ((A.sum_marks d j ht (fun k =>
    A.childTree d j k (lastScore H k))).trans ?_)
  · unfold Forest.L
    exact sum_congr rfl fun k _ => congrArg (_ * ·) (A.last_cost d j ht k H)
  · simp only [lastScore_snoc,eventTree]

theorem selected_L (good : Record S V C t → Prop)
    (H : A.Chosen d j good → Index V C → (V → C) → ℝ)
    (hH : A.OnMarks d j good H) (ht : t < Fintype.card S) :
    (A.orderForest d j t).L (A.markedPairing d j ht)
      (A.markedScore d j (A.selectedScore d j good H)) =
    Masks.avg (A.parentWeight d j good) (fun w =>
      ∑ y, (A.endFrame d j w.val.1).eventMass (j w.val.2.val) (some y) *
        A.eventTree d j w.val.1 w.val.2 (some y) (H w y)) := by
  rw [L_snoc]
  exact A.sum_reports d j good H hH (A.eventTree d j)
    (fun h i e => by simp [eventTree,childTree,finE])

end Endpoint.History.Frame
end
