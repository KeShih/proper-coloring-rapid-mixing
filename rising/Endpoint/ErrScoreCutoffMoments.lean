import Endpoint.ErrScoreCutoff

/-! # Transfer of both exceptional-score moments -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame.Draws

open ReportLaw JointReport Masks

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}
    {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
    (P : A.Draws d j good W) (f : (V → C) → ℝ)

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)
local notation "ν" => (A.parentWeight d j good)

variable {L : ∀ w : A.Chosen d j good, (P.raw f w).Lift ↥A.space}
    (b : ∀ w : A.Chosen d j good, Parent.Cutoff (L w))

/-- The likelihood and posterior are unchanged when the auxiliary score is
replaced. No reconstruction identity is needed for this comparison. -/
private def comparison (w : I) : Parent ↥(B w.val.1).space (Index V C)  := { P.raw f w with
  H x y := (P.raw f w).t x y * (P.raw f w).e y * (b w).π x y
  regular _ := false
  support x y h := by rw [h,zero_mul,zero_mul]
  exact_on_regular _ h := by cases h }

omit [Fintype S] [DecidableEq S] in
private theorem price_bound (w : I) : (P.comparison f b w).cost ≤ (b w).U := by
  apply sum_le_sum
  intro x _
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) ((P.raw f w).μ_nonneg x)
  apply mul_le_mul_of_nonneg_left _ ((P.raw f w).p_nonneg x y)
  let R := P.raw f w
  change (R.t x y * R.e y * (b w).π x y) ^ 2 / R.t x y ≤ R.t x y * (b w).π x y * R.e y ^ 2
  rcases (R.t_nonneg x y).eq_or_lt with h|h
  · simp only [← h,zero_mul,div_zero,le_refl]
  apply (div_le_iff₀ h).mpr
  have hp := mul_le_of_le_one_right ((b w).lower x y) ((b w).upper x y)
  have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg (R.t x y * R.e y))
  linear_combination hh

omit [Fintype S] [DecidableEq S] in
theorem cutoff_moments (hl : P.CutoffLocal f b) (w : I) :
    (b w).covariance = (∑ y, (B w.val.1).eventMass (j w.val.2.val) (some y) *
      (B w.val.1).eventCov d (A.endMean d j f w.val.1) (j w.val.2.val) (some y)
        (P.cutoffScore f b w y)) ∧
    (∑ y, (B w.val.1).eventMass (j w.val.2.val) (some y) *
      (B w.val.1).eventSq d (j w.val.2.val) (some y) (P.cutoffScore f b w y)) ≤ (b w).U := by
  have h := (B w.val.1).parent_local d (A.endMean d j f w.val.1)
    (j w.val.2.val) (P.comparison f b w) w.property.2.2
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (P.cutoffScore f b w)
  have he : ∀ y σ, (P.raw f w).p σ y ≠ 0 → (P.comparison f b w).H σ y =
      P.cutoffScore f b w y (outcome (j w.val.2.val) d (some y) σ.val) := by
    intro y σ hs
    rw [cutoffScore,P.cutoff_eval f b hl w y σ hs]
    exact mul_right_comm _ _ _
  exact ⟨(h he).2.1, (h he).2.2.trans (P.price_bound f b w)⟩

theorem cutoff_covariance (ht : t < Fintype.card S) (hl : P.CutoffLocal f b) :
    (A.markedPairing d j ht).bracket ((A.markedChannel d j t).F f)
      (A.markedScore d j (A.selectedScore d j good (P.cutoffScore f b))) (Fin.last t) =
      avg ν (fun w => (b w).covariance) := by
  rw [A.selected_bracket d j f good _ (P.cutoffOnMarks f b) ht]
  exact sum_congr rfl fun w _ => congrArg (ν w * ·) (P.cutoff_moments f b hl w).1.symm

theorem cutoff_Q (ht : t < Fintype.card S) (hl : P.CutoffLocal f b) :
    (A.markedPairing d j ht).Q
      (A.markedScore d j (A.selectedScore d j good (P.cutoffScore f b))) ≤
      avg ν (fun w => (b w).U) := by
  rw [A.selected_Q d j good _ (P.cutoffOnMarks f b) ht]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (P.cutoff_moments f b hl w).2 (A.parentWeight_nonneg d j good w)

end Endpoint.History.Frame.Draws
end
