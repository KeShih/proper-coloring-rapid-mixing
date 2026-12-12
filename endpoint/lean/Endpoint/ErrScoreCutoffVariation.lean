import Endpoint.ErrScoreCutoffFits

/-! # The report ratio does not increase the cutoff variation constant -/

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

private lemma scale_variation {r K x y k q : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (h : (y - x)^2 ≤ K * (x + y) * k^2 / q^2) :
    (r * y - r * x)^2 ≤ K * (r * x + r * y) * k^2 / q^2 := by
  rw [← mul_sub,mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right (show r ^ 2 ≤ r from
    by rw [sq]; exact mul_le_of_le_one_right hr hu) (sq_nonneg _)) ?_
  exact (mul_le_mul_of_nonneg_left h hr).trans_eq (by ring)

omit [Fintype S] [DecidableEq S] in
theorem cutoff_variation_aux (hl : P.CutoffLocal f b) (w : I) (y : Index V C)
    {K k : ℝ} {x z : V → C} {σ τ : ↥(B w.val.1).space}
    (hs : P.fits f w y x σ) (ht : P.fits f w y z τ)
    (h : ((b w).π τ y - (b w).π σ y)^2 ≤
      K * ((b w).π σ y + (b w).π τ y) * k^2 / (Fintype.card C : ℝ)^2) :
    (P.cutoffWeight f b w y z - P.cutoffWeight f b w y x)^2 ≤
      K * (P.cutoffWeight f b w y x + P.cutoffWeight f b w y z) * k^2 /
        (Fintype.card C : ℝ)^2 := by
  rw [P.cutoffWeight_eq f b hl w y x σ hs,P.cutoffWeight_eq f b hl w y z τ ht,
    P.ratio_on_pass f w y τ σ ht.1 hs.1]
  exact scale_variation ((P.raw f w).t_nonneg _ _) ((P.raw f w).t_le _ _) h

end Endpoint.History.Frame.Draws
end
