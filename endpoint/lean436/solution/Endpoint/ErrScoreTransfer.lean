import Endpoint.ErrScoreOrder
import Endpoint.ErrScoreLift
import Endpoint.ErrScoreScalar

/-! # Simultaneous auxiliary covariance and error bounds under the original law -/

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

local notation "I" => (A.Chosen d j good)
local notation "ν" => (A.parentWeight d j good)
local notation "Y" => (A.varianceSeq d j f (t+1) / (t + 1 : ℝ) + E)
local notation "m" => (Fintype.card S : ℝ)

def errConstant (K G : ℝ) := (5 * G + 2) * (2 + 128 * K) + 1

include R in
theorem transfer_error {K G : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G)
    (J : I → ℝ) (hJ : ∀ w, 0 ≤ J w)
    (χ : ∀ w : I, ↥(A.endFrame d j w.val.1).space → ℝ)
    (hχ : ∀ w, (b w).Covers (χ w))
    (hd : ∀ w, (P.raw f w).d = avg (P.raw f w).μ ((P.raw f w).clipped (χ w)))
    (hdisp : ∀ w, avg (P.raw f w).μ (P.raw f w).dispersion ≤ G * J w)
    (hvar : ∀ w, (P.raw f w).centeredVar (χ w) ≤ G * (J w + (b w).U))
    (hpair : (avg ν J / 2) ^ 2 ≤ 16 * K * m * Y * avg ν J)
    (hcov : avg ν (fun w => (b w).covariance) ^ 2 ≤ 16 * K * m * Y * avg ν (fun w => (b w).U))
    {D : ℕ} (hD : errConstant K G ≤ D) :
    avg ν (fun w => (P.raw f w).error) ≤ D * m * Y := by
  have he : 0 ≤ A.varianceSeq d j f (t+1) / (t + 1 : ℝ) :=
    div_nonneg (R.next_nonneg d) (by positivity)
  have hy : 0 ≤ Y := add_nonneg he R.nonneg
  have hbad := (P.historyLift_le f bad hirr R.ht.le).trans
    (mul_le_mul_of_nonneg_left (R.bad_le.trans (le_add_of_nonneg_left he)) (Nat.cast_nonneg _))
  refine (averaged_error ν (A.parentWeight_nonneg d j good) (P.raw f)
    (P.historyLift f bad hirr) b J hJ (K := 5 * G + 2) (by positivity)
    (by positivity) (by positivity) hbad (fun w => (b w).scalar_bound (χ w)
      (hχ w) (hd w) hG (hJ w) (hdisp w) (hvar w)) hpair hcov).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)) hy)
  unfold errConstant
  exact le_of_eq (by ring)

end Endpoint.History.Frame.Draws
end
