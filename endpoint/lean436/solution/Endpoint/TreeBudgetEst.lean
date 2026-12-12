import Endpoint.TreeBudgetEstCore

/-! # Full mask estimates along the terminal report's tree moves -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport ScoreSlots

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype W] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (h : Record S V C t) (i : Free h) (z : Index V C)

local notation "B" => (endFrame A d j h)
local notation "r" => (SimpleGraph.neighborFinset (Frame.graph B) (j i.val))
local notation "k" => (snoc h i (some z))
local notation "s" => (original B (j i.val))
local notation "v₀" => (memo B (j i.val))
local notation "X" => (childSpace A d j k)
def childSlots (τ : ↥X) : V → Option C :=
  slots v₀ (B).graph (j i.val) τ.val

local notation "x" => (childSlots A d j h i z)
local notation "q" => (Fintype.card C : ℝ)
variable (hn : (A.childSpace d j (snoc h i (some z))).Nonempty) {ρ : ℝ}
    (D : Draw ((A.endFrame d j h).original (j i.val)) ρ W)

local notation "M₀" => (childMoves A d j (snoc h i (some z)) hn)

theorem child_estimates (Z : (V → Option C) → W → ℝ) (n : ℕ)
    (σ₀ : ↥X) (w : W × Fin n)
    (hmass : 0 < A.mass d (schedule j h) h.2)
    (he : (B).eventMass (j i.val) (some z) ≠ 0)
    (hsep : D.Separated n)
    (hw : D.mix r z (x σ₀) n w ≠ 0)
    {C₀ U V₀ : ℝ} (hC : 304 ≤ C₀)
    (hfull : ∀ τ, ∑ y, D.full x w.1 τ y ≤ C₀ * q)
    (hval : ∀ τ, D.mult x r (fun τ => Z (x τ)) n w τ ^ 2 ≤ U)
    (hslope : ∀ (τ : ↥X) (y : V → C), y ∈ A.orderTrees d j k τ.val →
      (D.mult x r (fun τ => Z (x τ)) n w (ScoreDiff.Moves.flip M₀ τ y) -
        D.mult x r (fun τ => Z (x τ)) n w τ) ^ 2 ≤ V₀ * ScoreDiff.Moves.k M₀ τ y ^ 2) :
    ScoreDiff.Moves.Estimates M₀ (D.full x w.1) ScoreSlots.length
      (D.mult x r (fun τ => Z (x τ)) n w) q C₀ U V₀ := by
  let Q := D.Q w.1
  have hq : ∀ v ∈ Q, tests z v = .any :=
    D.mix_untested hw (hsep w.1 (D.mix_positive hw) w.2.val w.2.isLt).1
  have hS : (Q ∩ r).card ≤ Fintype.card C :=
    (card_le_card inter_subset_right).trans
      ((card_le_card ((B).sub (j i.val))).trans ((B).slack (j i.val)).le)
  have hf (τ : ↥X) : D.full x w.1 τ = raw s Q (Q ∩ r) v₀ τ.val :=
    D.full_restrict v₀ (B).graph (j i.val) w.1 τ.val
  refine ⟨A.childMoves_count d j k hn, ?_, hfull, ?_, ?_, hval, hslope⟩
  · intro τ y
    rw [hf]
    exact raw_nonneg ..
  · intro τ y hy
    simp only [hf, A.childMoves_flip d j k hn τ y hy]
    exact (full_variation s Q (Q ∩ r) v₀ τ.val y).trans
      (mul_le_mul hC (A.changed_read_le d j h i z hmass he Q hq τ.val y)
        (Nat.cast_nonneg _) (by linarith))
  · intro τ u
    rw [hf τ]
    refine le_trans ?_ (loss_bound s Q (Q ∩ r) v₀ (A.child_outgoing d j k τ) hS u)
    refine sum_le_sum fun y hy => ?_
    rw [hf, A.childMoves_flip d j k hn τ y hy]

end Endpoint.History.Frame
