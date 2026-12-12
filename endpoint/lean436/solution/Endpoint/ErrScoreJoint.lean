import Endpoint.ErrScoreCenter
import Endpoint.ErrScorePair
import Endpoint.ErrScoreCutoffMoments

/-! # Joint control of dispersion and the exceptional region -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame.Draws

open ReportLaw Masks
universe u

variable {V S : Type u} {C : Type} {W : Type*} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] [Fintype W]
  {t : ℕ} {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ) {bad : (V → C) → Prop} [DecidablePred bad]
  {E : ℝ} (R : A.OrderBudget j f bad t E) (hirr : P.IrregularBad f bad)
  (b : ∀ w, Parent.Cutoff (P.historyLift f bad hirr w))

local notation "ν" => (A.parentWeight d j good)
local notation "M" => (A.markedPairing d j R.ht)

/-- A uniform difference cost for the pair comparison at each parent. -/
def PairTree (K : ℝ) : Prop :=
  ∀ w : A.Chosen d j good,
    (∑ y, (A.endFrame d j w.val.1).eventMass (j w.val.2.val) (some y) *
      A.eventTree d j w.val.1 w.val.2 (some y) (P.pairScore f w y)) ≤ K * (P.pairJ f w)

theorem pair_L (ht : t < Fintype.card S) {K : ℝ} (h : P.PairTree f K) :
    (A.orderForest d j t).L (A.markedPairing d j ht)
      (A.markedScore d j (A.selectedScore d j good (P.pairScore f))) ≤
      K * avg ν (P.pairJ f) := by
  rw [A.selected_L d j good _ (P.pairOnMarks f) ht]
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (h w) (A.parentWeight_nonneg d j good w)

theorem error_of_costs {K G : ℝ} (hK : 1 ≤ K) (hG : 0 ≤ G)
    (hs : P.PairSymmetric) (hdis : P.PairDisjoint) (hm : P.PairBound K)
    (hL : P.PairTree f K)
    (hl : P.CutoffLocal f b)
    (hu : (A.orderForest d j t).L M
      (A.markedScore d j (A.selectedScore d j good (P.cutoffScore f b))) ≤
      K * avg ν (fun w => (b w).U))
    (χ : ∀ w : A.Chosen d j good, ↥(A.endFrame d j w.val.1).space → ℝ)
    (hχ : ∀ w, (b w).Covers (χ w))
    (hd : ∀ w, (P.raw f w).d = avg (P.raw f w).μ ((P.raw f w).clipped (χ w)))
    (hdisp : ∀ w, avg (P.raw f w).μ (P.raw f w).dispersion ≤ G * P.pairJ f w)
    (hvar : ∀ w, (P.raw f w).centeredVar (χ w) ≤ G * (P.pairJ f w + (b w).U))
    {D : ℕ} (hD : errConstant K G ≤ D) :
    avg ν (fun w => (P.raw f w).error) ≤ D * (Fintype.card S : ℝ) *
      (A.varianceSeq d j f (t+1) / (t+1 : ℝ) + E) := by
  have hK' : 0 ≤ K := zero_le_one.trans hK
  refine P.transfer_error f R hirr b hK' hG (P.pairJ f) (P.pairJ_nonneg f)
    χ hχ hd hdisp hvar ?_ ?_ hD
  · have hj : 0 ≤ avg ν (P.pairJ f) :=
      sum_nonneg fun w _ => mul_nonneg (A.parentWeight_nonneg d j good w) (P.pairJ_nonneg f w)
    rw [← P.pair_covariance f R.ht hs hdis]
    exact R.squared _ (A.selectedScore_local d j good _ (P.pair_local f))
      hK' hj (P.pair_L f R.ht hL) (P.pair_Q f R.ht hdis hK' hm)
  · have hv : 0 ≤ avg ν (fun w => (b w).U) :=
      sum_nonneg fun w _ => mul_nonneg (A.parentWeight_nonneg d j good w) (b w).U_nonneg
    rw [← P.cutoff_covariance f b R.ht hl]
    exact R.squared _ (A.selectedScore_local d j good _ (P.cutoff_local f b))
      hK' hv hu ((P.cutoff_Q f b R.ht hl).trans (le_mul_of_one_le_left hv hK))

end Endpoint.History.Frame.Draws
end
