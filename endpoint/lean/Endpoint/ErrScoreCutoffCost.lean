import Endpoint.ErrScoreCutoffMoments
import Endpoint.ErrScoreCutoffTree

/-! # The tree budget for the exceptional cutoff -/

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

/-- A pointwise bound on changes of the restricted cutoff suffices. -/
def CutoffVariation (K : ℝ) : Prop :=
  ∀ (w : I) y, (B w.val.1).eventMass (j w.val.2.val) (some y) ≠ 0 →
    ∀ x ∈ ((B w.val.1).next (j w.val.2.val) d (some y)).space,
    ∀ z ∈ A.orderTrees d j (snoc w.val.1 w.val.2 (some y)) x,
      (P.cutoffWeight f b w y z - P.cutoffWeight f b w y x)^2 ≤
      K * (P.cutoffWeight f b w y x + P.cutoffWeight f b w y z) *
        ((A.orderForest d j t).k (snoc w.val.1 w.val.2 (some y)) (Fin.last t) x z)^2 /
          (Fintype.card C : ℝ)^2

omit [Fintype S] [DecidableEq S] in
theorem cutoff_price_sum (hl : P.CutoffLocal f b) (w : I) :
    ∑ y, (B w.val.1).eventMass (j w.val.2.val) (some y) *
      finE ((B w.val.1).next (j w.val.2.val) d (some y)).space (P.cutoffPrice f b w y) =
      (b w).U := by
  let D := B w.val.1
  let i := j w.val.2.val
  simp only [← eventMass_push, Parent.Cutoff.U,avg,mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun σ y =>
    (P.raw f w).μ σ * ((P.raw f w).p σ y *
      ((P.raw f w).t σ y * (b w).π σ y * ((P.raw f w).e y)^2)))]
  refine sum_congr rfl fun y _ => ?_
  let g := fun x => D.prob i (some y) x * P.cutoffPrice f b w y (outcome i d (some y) x)
  have hu : finE D.space g = ∑ σ : ↥D.space, (P.raw f w).μ σ * g σ.val := by
    change finE D.space g = ∑ σ : ↥D.space, 1 / (D.space.card : ℝ) * g σ.val
    rw [← mul_sum,sum_coe_sort,finE,div_eq_inv_mul,one_div]
  rw [hu]
  refine sum_congr rfl fun σ _ => ?_
  have hp : D.prob i (some y) σ.val = (P.raw f w).p σ y := by
    simp only [prob,if_pos (show D.live i from w.property.2.2)]
    rfl
  dsimp only [g]
  rw [hp]
  by_cases h : (P.raw f w).p σ y = 0
  · rw [h,zero_mul,zero_mul]
  rw [cutoffPrice,P.cutoff_eval f b hl w y σ h]

omit [Fintype S] [DecidableEq S] in
theorem cutoff_event_bound (w : I) (y : Index V C)
    (he : (B w.val.1).eventMass (j w.val.2.val) (some y) ≠ 0)
    {K : ℝ} (hK : 0 ≤ K) (hΔ : P.CutoffVariation f b K) :
    A.eventTree d j w.val.1 w.val.2 (some y) (P.cutoffScore f b w y) ≤
      2 * K * finE ((B w.val.1).next (j w.val.2.val) d (some y)).space (P.cutoffPrice f b w y) := by
  apply A.eventTree_cutoff d j _ _ _ _ _ hK
  · exact fun x _ => mul_nonneg (P.cutoffWeight_bounds f b w y x).1 (sq_nonneg _)
  intro x hx z hz
  have h := mul_le_mul_of_nonneg_right (hΔ w y he x hx z hz) (sq_nonneg ((P.raw f w).e y))
  unfold cutoffScore cutoffPrice
  rw [← sub_mul, mul_pow]
  exact h.trans_eq (by ring)

theorem cutoff_L (ht : t < Fintype.card S) (hl : P.CutoffLocal f b)
    {K : ℝ} (hK : 0 ≤ K) (hΔ : P.CutoffVariation f b K) :
    (A.orderForest d j t).L (A.markedPairing d j ht)
      (A.markedScore d j (A.selectedScore d j good (P.cutoffScore f b))) ≤
      2 * K * avg ν (fun w => (b w).U) := by
  rw [A.selected_L d j good _ (P.cutoffOnMarks f b) ht,avg,avg,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm _ (ν w),← P.cutoff_price_sum f b hl w]
  apply mul_le_mul_of_nonneg_left _ (A.parentWeight_nonneg d j good w)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  let D := B w.val.1
  let i := j w.val.2.val
  rw [mul_left_comm]
  by_cases he : D.eventMass i (some y) = 0
  · rw [he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (P.cutoff_event_bound f b w y he hK hΔ)
    (finE_nonneg _ (fun σ _ => D.prob_nonneg i (some y) σ))

end Endpoint.History.Frame.Draws
end
