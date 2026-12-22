import Endpoint.ErrScore
import Endpoint.ErrScorePairTree
import Endpoint.ErrScoreClipBoundary

/-! # Uniform error constant from the explicit categorical score costs -/

open Finset ColoringFiveQuarters Endpoint.Order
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
  {a b D : ℝ} (h : A.ExceptionThreshold j good bad a b D)
  (ha : P.ρ < a) (hb : 8 * P.ρ < b)

local notation "ν" => (A.parentWeight d j good)
local notation "Y" => (A.varianceSeq d j f (t+1) / (t+1 : ℝ) + E)
local notation "m" => (Fintype.card S : ℝ)
local notation "π" => (P.thresholdCutoff f hirr h ha hb)

def auxConstant (ρ a b : ℝ) :=
  max (max (1 + 2 / ρ ^ 2) (2 * (2 / ρ ^ 2 * 304))) (2 * Cutoff.diffC a b ρ)

include R in
theorem error_of_scalar (hρ : P.ρ ≤ 7/8) (hs : P.PairSymmetric) (hd : P.PairDisjoint)
    {G : ℝ} (hG : 0 ≤ G)
    (hsc : ∀ w, (P.raw f w).scalarCost ≤ G * (P.pairJ f w + (π w).U))
    {L : ℕ} (hL : G * (2 + 128 * auxConstant P.ρ a b) + 1 ≤ L) :
    avg ν (fun w => (P.raw f w).error) ≤ L * m * Y := by
  let K := auxConstant P.ρ a b
  have h₁ : 1 + 2 / P.ρ ^ 2 ≤ K := le_max_of_le_left (le_max_left ..)
  have h₂ : 2 * (2 / P.ρ ^ 2 * 304) ≤ K := le_max_of_le_left (le_max_right ..)
  have h₃ : 2 * Cutoff.diffC a b P.ρ ≤ K := le_max_right ..
  have hk : 1 ≤ K := (le_add_of_nonneg_right (by positivity)).trans h₁
  have hk' := zero_le_one.trans hk
  have he : 0 ≤ A.varianceSeq d j f (t+1) / (t + 1 : ℝ) :=
    div_nonneg (R.next_nonneg d) (by positivity)
  have hy : 0 ≤ Y := add_nonneg he R.nonneg
  have hbad := (P.historyLift_le f bad hirr R.ht.le).trans
    (mul_le_mul_of_nonneg_left (R.bad_le.trans (le_add_of_nonneg_left he)) (Nat.cast_nonneg _))
  have hJ : 0 ≤ avg ν (P.pairJ f) :=
    sum_nonneg fun w _ => mul_nonneg (A.parentWeight_nonneg d j good w) (P.pairJ_nonneg f w)
  have hU : 0 ≤ avg ν (fun w => (π w).U) :=
    sum_nonneg fun w _ => mul_nonneg (A.parentWeight_nonneg d j good w) (π w).U_nonneg
  refine (averaged_error ν (A.parentWeight_nonneg d j good) (P.raw f)
    (P.historyLift f bad hirr) π (P.pairJ f) (P.pairJ_nonneg f) hG
    (mul_nonneg (Nat.cast_nonneg _) hy) (D := 16 * K * m * Y)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk') (Nat.cast_nonneg _)) hy)
    hbad hsc ?_ ?_).trans ?_
  · rw [← P.pair_covariance f R.ht hs hd]
    exact R.squared _ (A.selectedScore_local d j good _ (P.pair_local f))
      hk' hJ (P.pair_L f R.ht (P.pair_tree f hd hρ h₂))
      (P.pair_Q f R.ht hd hk' (P.pair_bound h₁))
  · have hl := P.threshold_local f hirr h ha hb
    rw [← P.cutoff_covariance f π R.ht hl]
    exact R.squared _ (A.selectedScore_local d j good _ (P.cutoff_local f π))
      hk' hU ((P.threshold_L f hirr h ha hb R.ht).trans (mul_le_mul_of_nonneg_right h₃ hU))
      ((P.cutoff_Q f π R.ht hl).trans (le_mul_of_one_le_left hU hk))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)) hy)
    unfold K
    exact le_of_eq (by ring)

end Endpoint.History.Frame.Draws
end
