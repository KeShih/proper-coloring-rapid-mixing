import Endpoint.ErrScorePairTreeEstCore
import Endpoint.ErrScorePairTreeEstWeight

/-! # Tree variation and losses of the second restricted mask -/

open Finset ColoringFiveQuarters
noncomputable section

namespace Endpoint

open ReportLaw JointReport Thinning

variable {V C : Type*} [DecidableEq V] [Fintype C]

theorem Thinning.restricted_le_full (s Q r : Finset V) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 7/8) (z : Index V C) :
    restrictedWeight s ρ r Q z ≤ 2 / ρ ^ 2 * fullWeight s (7/8) Q z := by
  have h1 : ρ ≤ 1 := by linarith
  refine (restrictedWeight_bounds s ρ r hρ h1 Q z).2.trans ?_
  have h0 := mul_nonneg (show 0 ≤ 2 / ρ ^ 2 by positivity)
    (fullWeight_nonneg s (7/8) (by norm_num) Q z)
  rcases z with _ | _ | ⟨c,_ | _,P,N⟩
  · apply le_mul_of_one_le_left (Nat.cast_nonneg _)
    exact (le_div_iff₀ (by positivity : 0 < ρ ^ 2)).mpr (by nlinarith)
  · exact h0
  · exact h0
  · rw [uncapped]
    split
    · rename_i h
      have hok : sizeOK true P.card ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N :=
        ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
      rw [fullWeight, if_pos hok, if_pos rfl]
      exact pair_restricted_le_full s Q P N hρ hρ' h.1
    exact h0

namespace History.Frame

variable {S W : Type*} [Fintype V] [DecidableEq C] [Fintype W]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (h : Record S V C t) (i : Free h) (z : Index V C)

local notation "B" => (endFrame A d j h)
local notation "r" => (SimpleGraph.neighborFinset (Frame.graph B) (j i.val))
local notation "k" => (snoc h i (some z))
local notation "s" => (original B (j i.val))
local notation "X" => (childSpace A d j k)
local notation "x" => (fun τ : {τ // τ ∈ X} =>
  slots (memo B (j i.val)) (Frame.graph B) (j i.val) (Subtype.val τ))

theorem pair_estimates (hn : (X).Nonempty) {ρ : ℝ} (D : Draw s ρ W) (σ₀ : ↥X) (w : W)
    (hmass : 0 < A.mass d (schedule j h) h.2)
    (he : (B).eventMass (j i.val) (some z) ≠ 0)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 7/8)
    (hd : ∀ m, D.μ m ≠ 0 → Disjoint (D.R m 0) (D.R m 1))
    (hw : D.μ w ≠ 0) (hu : D.U (x σ₀) r w 0 z ≠ 0) :
    (A.childMoves d j k hn).PairTreeData (fun τ => D.U (x τ) r w 1)
      ScoreSlots.length (Fintype.card C) (2 / ρ ^ 2 * 304) :=
  A.pair_estimates_of_scale d j h i z hn D σ₀ w hmass he hρ (by linarith) hd hw hu
    (by positivity) (restricted_le_full s (D.R w 1) r hρ hρ')

end History.Frame
end Endpoint
end
