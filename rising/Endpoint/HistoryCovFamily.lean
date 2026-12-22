import Endpoint.HistoryCovDraw
import Endpoint.HistoryCovSum

/-! # The joint draw at each live selected parent -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport Masks

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}

structure Draws (A : Frame V C) (d : C) (j : S ↪ V) (good : Record S V C t → Prop)
    (W : Type*) [Fintype W] where
  ρ : ℝ
  hρ : 0 < ρ
  small : ρ < 1
  D : ∀ w : A.Chosen d j good, Draw ((A.endFrame d j w.val.1).original (j w.val.2.val)) ρ W
  center : A.Chosen d j good → ℝ
  reg : A.Chosen d j good → (V → Option C) → Bool
  Z : A.Chosen d j good → (V → Option C) → W → ℝ
  n : ℕ

namespace Draws

variable {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ)

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)
local notation "F" => (A.endMean d j f)
local notation "ν" => (A.parentWeight d j good)

omit [Fintype S] [DecidableEq S] in
lemma inhabited_frame (w : I) : (B w.val.1).space.Nonempty :=
  A.cov_space_nonempty d _ _ w.property.2.1.ne'

def raw (w : I) : Parent ↥(B w.val.1).space (Index V C) :=
  let b := B w.val.1
  let i := j w.val.2.val
  (P.D w).parent (b.memo i) b.graph b.palette i d (F w.val.1) P.hρ P.small
    (b.slack i) (b.sub i) (b.legal i w.property.2.2) (inhabited_frame w) (P.center w)
    (fun σ => P.reg w (slots (b.memo i) b.graph i σ.val))
    (fun σ => P.Z w (slots (b.memo i) b.graph i σ.val)) P.n

def parents (w : I) : Parent (V → C) (Index V C) :=
  (P.raw f w).extend (inhabited_frame w)

def score (w : I) : Index V C → (V → C) → ℝ :=
  (B w.val.1).drawScore d (F w.val.1) (j w.val.2.val) (P.D w) (P.reg w) (P.Z w) P.n

omit [Fintype S] [DecidableEq S] in
theorem onMarks : A.OnMarks d j good (P.score f) := by
  intro w y he hm
  funext τ
  exact (B w.val.1).drawScore_zero d _ _ _ _ _ _ P.hρ P.small y τ
    (A.ratio_zero_of_not_marked d j _ _ _ _ _ w.property.2.1 he hm)

variable (H : A.Chosen d j good → Index V C → (V → C) → ℝ)

/-- Agreement with the actual score on outputs of positive likelihood. -/
def Represents : Prop :=
  ∀ w y (σ : ↥(B w.val.1).space), (B w.val.1).likelihood (j w.val.2.val) y σ.val ≠ 0 →
    P.score f w y (outcome (j w.val.2.val) d (some y) σ.val) =
      H w y (outcome (j w.val.2.val) d (some y) σ.val)

omit [Fintype S] [DecidableEq S] in
theorem local_law (h : P.Represents f H) (w : I) :
    let b := B w.val.1
    let i := j w.val.2.val
    (P.parents f w).loss = b.reportLoss d (F w.val.1) i ∧
    (P.parents f w).covariance = ∑ y, b.eventMass i (some y) *
      b.eventCov d (F w.val.1) i (some y) (H w y) ∧
    (∑ y, b.eventMass i (some y) * b.eventSq d i (some y) (H w y)) ≤ (P.parents f w).cost := by
  dsimp only [parents]
  rw [Parent.extend_loss, Parent.extend_covariance, Parent.extend_cost]
  apply (B w.val.1).parent_local d (F w.val.1) (j w.val.2.val) (P.raw f w)
    w.property.2.2 (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (H w)
  intro y σ hs
  exact ((B w.val.1).drawScore_parent d _ _ (P.D w) (P.reg w) (P.Z w) P.n
    P.hρ P.small w.property.2.2 (inhabited_frame w) (P.center w) y σ).trans (h w y σ hs)

theorem loss : avg ν (fun w => (P.parents f w).loss) = A.selectedSum d j f good := by
  refine Eq.trans ?_ (A.selected_loss d j f good)
  exact sum_congr rfl fun w _ => congrArg (ν w * ·)
    (P.local_law f (P.score f) (fun _ _ _ _ => rfl) w).1

theorem covariance (ht : t < Fintype.card S) (hH : A.OnMarks d j good H)
    (h : P.Represents f H) :
    avg ν (fun w => (P.parents f w).covariance) =
      (A.markedPairing d j ht).bracket ((A.markedChannel d j t).F f)
        (A.markedScore d j (A.selectedScore d j good H)) (Fin.last t) := by
  rw [A.selected_bracket d j f good H hH ht]
  exact sum_congr rfl fun w _ => congrArg (ν w * ·) (P.local_law f H h w).2.1

theorem cost_Q (ht : t < Fintype.card S) (hH : A.OnMarks d j good H)
    (h : P.Represents f H) :
    (A.markedPairing d j ht).Q (A.markedScore d j (A.selectedScore d j good H)) ≤
      avg ν (fun w => (P.parents f w).cost) := by
  rw [A.selected_Q d j good H hH ht]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (P.local_law f H h w).2.2
    (A.parentWeight_nonneg d j good w)

end Draws
end Endpoint.History.Frame
end
