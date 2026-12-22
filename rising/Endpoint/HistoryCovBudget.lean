import Endpoint.HistoryCovFamily
import Endpoint.ScoreParent

/-! # Averaging the conditional mask estimates -/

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

/-- The full mass bound can vary across sites. Only the bounds on the
multiplier and the residual enter the coefficient of the loss. -/
def Budget (K : ℕ) : Prop :=
  ∀ w : I, ∃ b l u : ℝ, 0 ≤ b ∧ 0 ≤ u ∧ 2 * ((P.n : ℝ) ^ 2 * b + u) ≤ K ∧
    ∀ σ : ↥(B w.val.1).space,
      let i := j w.val.2.val
      let a := B w.val.1
      let x := slots (a.memo i) a.graph i σ.val
      (P.D w).Bounds x (a.graph.neighborFinset i) (P.Z w x) P.n (P.reg w x) b l u

omit [Fintype S] [DecidableEq S] in
theorem raw_cost {K : ℕ} (h : P.Budget K) (w : I) :
    (P.raw f w).cost ≤ K * (P.raw f w).loss := by
  obtain ⟨b,l,u,hb,hu,hK,hw⟩ := h w
  let a := B w.val.1
  let i := j w.val.2.val
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (P.raw f w).loss_nonneg)
  exact (P.D w).parent_cost (a.memo i) a.graph a.palette i d (A.endMean d j f w.val.1)
    P.hρ P.small (a.slack i) (a.sub i) (a.legal i w.property.2.2) (inhabited_frame w)
    (P.center w) (fun σ => P.reg w (slots (a.memo i) a.graph i σ.val))
    (fun σ => P.Z w (slots (a.memo i) a.graph i σ.val)) P.n (L₀ := l) hb hu hw

theorem weighted_cost {K : ℕ} (h : P.Budget K) :
    avg ν (fun w => (P.parents f w).cost) ≤ K * avg ν (fun w => (P.parents f w).loss) := by
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm _ (ν w)]
  apply mul_le_mul_of_nonneg_left _ (A.parentWeight_nonneg d j good w)
  dsimp only [parents]
  rw [Parent.extend_cost, Parent.extend_loss]
  exact P.raw_cost f h w

theorem error :
    avg ν (fun w => (P.parents f w).error) = avg ν (fun w => (P.raw f w).error) := by
  exact sum_congr rfl fun w _ => congrArg (ν w * ·) (Parent.extend_error _ _)

end Endpoint.History.Frame.Draws
end
