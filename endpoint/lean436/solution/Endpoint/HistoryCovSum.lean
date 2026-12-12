import Endpoint.HistoryCovSites

/-! # Averaging a supported score over the selected parent measure -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (f : (V → C) → ℝ) (good : Record S V C t → Prop)


def selectedScore (H : A.Chosen d j good → Index V C → (V → C) → ℝ) : Scores S V C t :=
  fun h i e =>
    if hw : A.chosen d j good ⟨h,i⟩ then
      e.elim 0 (H ⟨⟨h,i⟩,hw⟩)
    else 0

def OnMarks (H : A.Chosen d j good → Index V C → (V → C) → ℝ) : Prop :=
  ∀ w y, (A.endFrame d j w.val.1).eventMass (j w.val.2.val) (some y) ≠ 0 →
    ¬ A.marked d j (snoc w.val.1 w.val.2 (some y)) → H w y = 0

variable (H : A.Chosen d j good → Index V C → (V → C) → ℝ)
    (hH : A.OnMarks d j good H)

include hH in
theorem sum_reports
    (g : ∀ h : Record S V C t, Free h → Event V C → ((V → C) → ℝ) → ℝ)
    (hg : ∀ h i e, g h i e 0 = 0) :
    (∑ h : Record S V C t, A.ord d j h * ∑ i : Free h, ∑ e : Event V C,
      if A.marked d j (snoc h i e) then
        (A.endFrame d j h).eventMass (j i.val) e *
          g h i e (A.selectedScore d j good H h i e) else 0) =
    Masks.avg (A.parentWeight d j good) (fun w =>
      ∑ y, (A.endFrame d j w.val.1).eventMass (j w.val.2.val) (some y) *
        g w.val.1 w.val.2 (some y) (H w y)) := by
  rw [sum_chosen]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hw : A.chosen d j good ⟨h,i⟩
  · rw [dif_pos hw]
    apply congrArg (A.ord d j h * ·)
    rw [Fintype.sum_option]
    simp only [selectedScore, dif_pos hw, Option.elim, hg, mul_zero, ite_self, zero_add]
    refine sum_congr rfl fun y _ => ?_
    split
    · rfl
    · rename_i hm
      by_cases he : (A.endFrame d j h).eventMass (j i.val) (some y) = 0
      · rw [he,zero_mul]
      rw [hH ⟨⟨h,i⟩,hw⟩ y he hm,hg,mul_zero]
  · simp only [selectedScore, dif_neg hw, hg, mul_zero, ite_self, sum_const_zero]

include hH in
theorem selected_bracket (ht : t < Fintype.card S) :
    (A.markedPairing d j ht).bracket ((A.markedChannel d j t).F f)
      (A.markedScore d j (A.selectedScore d j good H)) (Fin.last t) =
    Masks.avg (A.parentWeight d j good) (fun w =>
      ∑ y, (A.endFrame d j w.val.1).eventMass (j w.val.2.val) (some y) *
        (A.endFrame d j w.val.1).eventCov d (A.endMean d j f w.val.1)
          (j w.val.2.val) (some y) (H w y)) := by
  rw [bracket_snoc]
  exact A.sum_reports d j good H hH (fun h i e =>
    (A.endFrame d j h).eventCov d (A.endMean d j f h) (j i.val) e)
    (fun h i e => by simp [eventCov,finE])

include hH in
theorem selected_Q (ht : t < Fintype.card S) :
    (A.markedPairing d j ht).Q (A.markedScore d j (A.selectedScore d j good H)) =
    Masks.avg (A.parentWeight d j good) (fun w =>
      ∑ y, (A.endFrame d j w.val.1).eventMass (j w.val.2.val) (some y) *
        (A.endFrame d j w.val.1).eventSq d (j w.val.2.val) (some y) (H w y)) := by
  rw [Q_snoc]
  exact A.sum_reports d j good H hH (fun h i e =>
    (A.endFrame d j h).eventSq d (j i.val) e)
    (fun h i e => by simp [eventSq,finE])

end Endpoint.History.Frame
end
