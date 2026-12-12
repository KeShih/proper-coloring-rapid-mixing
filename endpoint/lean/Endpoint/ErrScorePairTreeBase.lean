import Endpoint.ErrScorePairTreeCost
import Endpoint.ErrScorePairTreePush
import Endpoint.DrawEstimateRaw

/-! # The comparison score on all feasible children -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame.Draws
open ReportLaw JointReport Masks

universe u

variable {V S : Type u} {C : Type} {W : Type*} [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] [Fintype W]
  {t : ℕ} {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ)
  (w : A.Chosen d j good) (y : Index V C)

local notation "B" => (A.endFrame d j (Sigma.fst (Subtype.val w)))
local notation "v" => (j (Subtype.val (Sigma.snd (Subtype.val w))))
local notation "D" => (P.D w)
local notation "R" => (SimpleGraph.neighborFinset (Frame.graph (A.endFrame d j (Sigma.fst (Subtype.val w)))) (j (Subtype.val (Sigma.snd (Subtype.val w)))))
local notation "Y" => (snoc (Sigma.fst (Subtype.val w)) (Sigma.snd (Subtype.val w)) (some y))
local notation "X" => (A.childSpace d j (snoc (Sigma.fst (Subtype.val w)) (Sigma.snd (Subtype.val w)) (some y)))
local notation "q" => (Fintype.card C : ℝ)

omit [Fintype S] [DecidableEq S] in
theorem pair_bound {K : ℝ} (hK : 1 + 2 / P.ρ ^ 2 ≤ K) : P.PairBound K := by
  intro w σ u
  exact (Thinning.restricted_raw_bound _ _ _ _
    ((A.endFrame d j w.val.1).slack (j w.val.2.val)).le
    ((P.D w).subset u 1) P.hρ P.small.le).trans
      (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

omit [Fintype S] [DecidableEq S] in
theorem pair_child (hd : P.PairDisjoint) (hm : (B).eventMass v (some y) ≠ 0)
    (a : ↥X) :
    P.pairScore f w y a.val = (D).pairH (slotAt w a.val) R (P.raw f w).e y := by
  obtain ⟨σ,hσ,ho⟩ := A.lift_child d j w.val.1 w.val.2 y hm a
  rw [← ho, pairScore]
  rw [(B).extendScore_eq d v (P.rawPair f w)
    ((B).pairH_local d v (D) (P.raw f w).e (hd w)) y σ hσ]
  rfl

end Endpoint.History.Frame.Draws
end
