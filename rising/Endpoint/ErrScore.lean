import Endpoint.ErrScoreJoint
import Endpoint.ErrScoreCutoffCost
import Endpoint.ErrScoreLiftSupport

/-! # The two auxiliary scores in the categorical reveal -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw Masks JointReport
universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (good : Record S V C t → Prop)
  {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8) (c₁ : ℝ)
  (reg : A.Chosen d j good → (V → Option C) → Bool)
  (f : (V → C) → ℝ) (χ : ∀ w : A.Chosen d j good, ↥(A.endFrame d j w.val.1).space → ℝ)
  {bad : (V → C) → Prop} [DecidablePred bad] {E : ℝ} (R : A.OrderBudget j f bad t E)

local notation "P" => (A.centeredDraws d j good hρ hs c₁ reg f χ)
local notation "I" => (A.Chosen d j good)

/-- All means and the score center are computed on the chosen parent.
The two order estimates now follow from per-parent mask and tree costs. -/
theorem score_of_local_costs {a b K G : ℝ} {D : ℕ}
    (hg : good = fun h => Small A.graph j (R.a * R.q) (selected h.1))
    (hth : A.ExceptionThreshold j good bad a b (R.a * R.q))
    (hr : (P).RegularAt f a b)
    (π : ∀ w : I, Parent.Cutoff ((P).historyLift f bad ((P).irregular_of_counts f hth hr) w))
    (hK : 1 ≤ K) (hG : 0 ≤ G)
    (hb : (P).PairBound K) (hp : (P).PairTree f K)
    (hl : (P).CutoffLocal f π) (hv : (P).CutoffVariation f π (K / 2))
    (hχ : ∀ w, (π w).Covers (χ w))
    (hdisp : ∀ w, avg ((P).raw f w).μ ((P).raw f w).dispersion ≤ G * (P).pairJ f w)
    (hvar : ∀ w, ((P).raw f w).centeredVar (χ w) ≤ G * ((P).pairJ f w + (π w).U))
    (hD : Draws.errConstant K G ≤ D)
    (hc : (P).Budget D) (htree : (P).TreeBudget f D) :
    Nonempty (A.ScoreBounds d j f R.ht R.a E R.q D) := by
  let center := A.eightCenter d j good hρ hs c₁ reg f χ
  refine A.eight_score_bounds d j good hρ hs c₁ center reg f R.ht hg hc htree ?_
  refine (P).error_of_costs f R ((P).irregular_of_counts f hth hr) π hK hG
    (A.eight_pairSymmetric d j good hρ hs c₁ center reg)
    (A.eight_pairDisjoint d j good hρ hs c₁ center reg)
    hb hp hl ?_ χ hχ (A.centeredDraws_scalar d j good hρ hs c₁ reg f χ) hdisp hvar hD
  have hu := (P).cutoff_L f π R.ht hl (show 0 ≤ K / 2 by linarith) hv
  rwa [show 2 * (K / 2) = K by ring] at hu

end Endpoint.History.Frame
end
