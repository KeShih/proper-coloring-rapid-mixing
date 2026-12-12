import Endpoint.HistoryCovBudget
import Endpoint.HistoryCovTree
import Endpoint.HistoryCovMark
import Endpoint.HistoryCovMaskLocal
import Endpoint.HistoryStep

/-! # Conditional estimates on the actual report experiment -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame.Draws

open ReportLaw JointReport Masks

universe u

variable {V S : Type u} {C : Type} {W : Type*}
  [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}
  {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ)

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)
local notation "ν" => (A.parentWeight d j good)

def localH (w : I) :=
  (B w.val.1).extendScore d (j w.val.2.val) (P.score f w)

def DisjointReads : Prop :=
  ∀ w : I, (P.D w).Separated P.n ∧ (P.D w).Reads P.n (P.Z w)

omit [Fintype S] [DecidableEq S] in
theorem localH_represents (hP : P.DisjointReads) : P.Represents f (P.localH f) := by
  intro w z σ hs
  symm
  exact (B w.val.1).extendScore_eq d (j w.val.2.val) (P.score f w)
    ((B w.val.1).drawScore_pass_local d _ _ (P.D w) (P.reg w) (P.Z w) P.n
      (hP w).1 (hP w).2) z σ hs

omit [Fintype S] [DecidableEq S] in
theorem localH_marked : A.OnMarks d j good (P.localH f) := by
  intro w z he hm
  exact (B w.val.1).extendScore_zero d _ _ z (P.onMarks f w z he hm)

/-- The difference estimate is a separate child-tree estimate for each
selected history and site. -/
def TreeBudget (K : ℕ) : Prop :=
  ∀ w : I, (∑ y, (B w.val.1).eventMass (j w.val.2.val) (some y) *
    A.eventTree d j w.val.1 w.val.2 (some y) (P.localH f w y)) ≤ K * (P.raw f w).loss

theorem weighted_tree (ht : t < Fintype.card S) {K : ℕ} (h : P.TreeBudget f K) :
    (A.orderForest d j t).L (A.markedPairing d j ht)
      (A.markedScore d j (A.selectedScore d j good (P.localH f))) ≤
      K * avg ν (fun w => (P.parents f w).loss) := by
  rw [A.selected_L d j good _ (P.localH_marked f) ht]
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm _ (ν w)]
  apply mul_le_mul_of_nonneg_left _ (A.parentWeight_nonneg d j good w)
  simp only [parents, Parent.extend_loss]
  exact h w

/-- Loss, covariance, locality and the second moment are consequences of
the report construction. The remaining estimates are on the raw draw
and the conditional child trees, with the actual selected history weights. -/
def toScoreBounds {a E : ℝ} {q K : ℕ} (ht : t < Fintype.card S)
    (hg : good = fun h => Small A.graph j (a * q) (selected h.1))
    (hr : P.DisjointReads) (hc : P.Budget K) (hL : P.TreeBudget f K)
    (he : avg ν (fun w => (P.raw f w).error) ≤
      K * (Fintype.card S : ℝ) * (A.varianceSeq d j f (t+1) / (t + 1 : ℝ) + E)) :
    A.ScoreBounds d j f ht a E q K where
  H := A.markedScore d j (A.selectedScore d j good (P.localH f))
  local_score := A.selectedScore_local d j good (P.localH f)
    (fun w => (B w.val.1).extendScore_local d _ _)
  Index := I
  X := V → C
  Y := Index V C
  «ν» := ν
  nonneg := A.parentWeight_nonneg d j good
  parents := P.parents f
  loss := (P.loss f).trans (congrArg (A.selectedSum d j f) hg)
  covariance := P.covariance f _ ht (P.localH_marked f) (P.localH_represents f hr)
  cost_Q := P.cost_Q f _ ht (P.localH_marked f) (P.localH_represents f hr)
  cost := P.weighted_cost f hc
  cost_L := P.weighted_tree f ht hL
  exceptional := (P.error f).trans_le he

end Endpoint.History.Frame.Draws
end
