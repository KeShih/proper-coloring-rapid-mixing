import Endpoint.ErrScoreReady
import Endpoint.ErrScoreScalarClip
import Endpoint.TreeBudget

/-! # The eight-mask score from the original exceptional event -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport Thinning
universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (good : Record S V C t → Prop)
  {ρ a b E c₁ : ℝ} (f : (V → C) → ℝ)
  {bad : (V → C) → Prop} [DecidablePred bad] (R : A.OrderBudget j f bad t E)

local notation "I" => (A.Chosen d j good)
local notation "Q" => (Fintype.card C : ℝ)

def regularDraw (a b : ℝ) (w : I) (x : V → Option C) : Bool := decide
  (a*Q ≤ ((Reports.legal (readDomain w) x).card : ℝ) ∧
    ∀ z, ((Reports.holders (readDomain w) x z).card : ℝ) ≤ 2*b*Q)

def maskConstant (ρ a b c₁ : ℝ) :=
  max (max (treeConstant c₁ ρ) (drawConstant c₁ ρ))
    (scalarCoefficient ρ a (Cutoff.scale (a/2) (4*b) 0) *
      (2 + 128 * Draws.auxConstant ρ a b) + 1)

/-- No postulated score, covariance or centering estimate remains.
The threshold for the constant is independent of the graph and schedule. -/
theorem score_from_threshold (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8)
    (hg : good = fun h => Small A.graph j (R.a * Q) (selected h.1))
    (h : A.ExceptionThreshold j good bad a b (R.a * Q))
    (ha : ρ < a) (hb : 8 * ρ < b)
    (haq : 2 ≤ a * Q) (hlarge : 8 ≤ ρ * Q)
    (hvirt : 4 * (R.a*Q + 4*b*Q) ≤ a*Q)
    (hc : 0 < c₁) (hsmall : c₁ ≤ ρ * (4*R.a) / 8)
    {L : ℕ} (hL : maskConstant ρ a b c₁ ≤ L) :
    Nonempty (A.ScoreBounds d j f R.ht R.a E (Fintype.card C) L) := by
  let reg : I → (V → Option C) → Bool := A.regularDraw d j good a b
  let χ : ∀ w : I, ↥(A.endFrame d j w.val.1).space → ℝ := clipAt a b
  let center := A.eightCenter d j good hρ hs c₁ reg f χ
  let P := A.centeredDraws d j good hρ hs c₁ reg f χ
  have hρb : ρ ≤ b := by linarith
  have hvirt' : 4* (R.a*Q) + 16*ρ*Q ≤ a*Q := by
    linarith [mul_le_mul_of_nonneg_right hρb (Nat.cast_nonneg (α:=ℝ) (Fintype.card C))]
  have hreg : ∀ w : I, ∀ x : V → Option C, reg w x →
      4 * R.a * Q ≤ ((Reports.legal (A.original (j w.val.2.val)) x).card : ℝ) := by
    intro w x hx
    have hu : 4 * R.a * Q ≤ a * Q := by
      linarith [show 0 ≤ ρ * Q by positivity]
    have hread : readDomain w = A.original (j w.val.2.val) := by
      rw [readDomain,endFrame,original_finish]
    rw [← hread]
    exact hu.trans (of_decide_eq_true hx).1
  have hr : P.RegularAt f a b := fun _ _ hl hm => decide_eq_true ⟨hl,hm⟩
  have hi := P.irregular_of_counts f h hr
  have hsc := A.clipped_scalar d j good hρ hs c₁ reg f hi h ha hb hr
    (fun _ _ hx => of_decide_eq_true hx) R.fixed R.margin haq hlarge hvirt hvirt'
  obtain ⟨hcst,herr⟩ := max_le_iff.mp hL
  refine A.eight_score_of_error d j good hρ hs c₁ center reg f R.ht hg h.initial
    R.margin hreg hc hsmall hcst ?_
  exact P.error_of_scalar f R hi h ha hb (show ρ ≤ 7/8 by linarith)
    (A.eight_pairSymmetric d j good hρ hs c₁ center reg)
    (A.eight_pairDisjoint d j good hρ hs c₁ center reg)
    (scalarCoefficient_nonneg hρ (hρ.trans ha) _) hsc herr

end Endpoint.History.Frame
end
