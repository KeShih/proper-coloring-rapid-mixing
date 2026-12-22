import Endpoint.HistoryCovNext
import Endpoint.HistoryCovParent
import Endpoint.HistoryCovLocal

/-! # The parent measure for the live centers in selected histories -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (f : (V → C) → ℝ) (good : Record S V C t → Prop)

abbrev Site (S V C : Type*) (t : ℕ) := Σ h : Record S V C t, Free h

def chosen (w : Site S V C t) : Prop :=
  good w.1 ∧ 0 < A.mass d (schedule j w.1) w.1.2 ∧ (A.endFrame d j w.1).live (j w.2.val)

abbrev Chosen := {w : Site S V C t // A.chosen d j good w}

def parentWeight (w : A.Chosen d j good) : ℝ := A.ord d j w.val.1

omit [DecidableEq S] in
theorem parentWeight_nonneg (w : A.Chosen d j good) : 0 ≤ A.parentWeight d j good w :=
  A.ord_nonneg d j w.val.1

omit [DecidableEq S] [Fintype S] in
lemma skip_report_loss (i : V) (hi : ¬A.live i) : A.reportLoss d f i = 0 := by
  rw [reportLoss,Fintype.sum_option]
  simp [eventMass,prob,hi,update,next,finE]

theorem sum_chosen (g : A.Chosen d j good → ℝ) :
    Masks.avg (A.parentWeight d j good) g =
      ∑ h : Record S V C t, ∑ i : Free h,
        if hw : A.chosen d j good ⟨h,i⟩ then A.ord d j h * g ⟨⟨h,i⟩,hw⟩ else 0 := by
  let k := fun w : Site S V C t =>
    if hw : A.chosen d j good w then A.ord d j w.1 * g ⟨w,hw⟩ else 0
  calc
    _ = ∑ w : A.Chosen d j good, k w.val := by
      refine sum_congr rfl fun w _ => ?_
      simp only [k, dif_pos w.property, parentWeight]
    _ = ∑ w : Site S V C t, k w := by
      rw [← sum_subtype (univ.filter (A.chosen d j good))
        (show ∀ w, w ∈ univ.filter (A.chosen d j good) ↔ A.chosen d j good w by simp) k]
      exact sum_subset (filter_subset _ _) fun w hw hn =>
        dif_neg fun h => hn (mem_filter.mpr ⟨hw,h⟩)
    _ = _ := Fintype.sum_sigma k

theorem selected_loss :
    Masks.avg (A.parentWeight d j good) (fun w =>
      (A.endFrame d j w.val.1).reportLoss d (A.endMean d j f w.val.1) (j w.val.2.val)) =
    A.selectedSum d j f good := by
  rw [sum_chosen,selectedSum]
  refine sum_congr rfl fun h _ => sum_congr (by ext i; simp) fun i _ => ?_
  by_cases hg : good h
  · rw [if_pos hg]
    by_cases hp : 0 < A.mass d (schedule j h) h.2
    · by_cases hi : (A.endFrame d j h).live (j i.val)
      · rw [dif_pos (show A.chosen d j good ⟨h,i⟩ from ⟨hg,hp,hi⟩)]
      · rw [dif_neg (show ¬ A.chosen d j good ⟨h,i⟩ from fun hh => hi hh.2.2),
          skip_report_loss _ _ _ _ hi,mul_zero]
    · have hm := (A.mass_nonneg d (schedule j h) h.2).antisymm (le_of_not_gt hp)
      rw [dif_neg (show ¬ A.chosen d j good ⟨h,i⟩ from fun hh => hp hh.2.1)]
      simp [ord,← hm]
  · rw [if_neg hg,zero_mul,dif_neg (show ¬ A.chosen d j good ⟨h,i⟩ from fun hh => hg hh.1)]

end Endpoint.History.Frame
end
