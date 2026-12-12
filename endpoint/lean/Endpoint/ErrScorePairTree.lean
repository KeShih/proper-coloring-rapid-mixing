import Endpoint.ErrScorePairTreeBase
import Endpoint.ErrScorePairTreeEst
import Endpoint.ErrScoreJoint

/-! # The tree price of disjoint comparisons on selected histories -/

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
theorem pair_child_cost (hd : P.PairDisjoint) (hρ : P.ρ ≤ 7/8)
    (hm : (B).eventMass v (some y) ≠ 0) :
    A.eventTree d j w.val.1 w.val.2 (some y) (P.pairScore f w y) ≤
    2 * (2 / P.ρ ^ 2 * 304) * finE X (P.pairPriceAt f w y) := by
  unfold eventTree childTree
  rcases (X).eq_empty_or_nonempty with h|hn
  · simp [h,finE]
  obtain ⟨a,ha⟩ := hn
  let a₀ : ↥X := ⟨a,ha⟩
  have hn : (X).Nonempty := ⟨a,ha⟩
  let M := A.childMoves d j Y hn
  let x := fun i : ↥X => slotAt w i.val
  have h := (D).pair_tree_cost x R y (P.raw f w).e ScoreSlots.length M a₀
    P.hρ P.small (slotAt_pass w y hm) (A.childMoves_reversible d j Y hn)
    ScoreSlots.length_pos (by positivity : 0 ≤ 2 / P.ρ ^ 2 * 304)
    (fun u hu hz => A.pair_estimates d j w.val.1 w.val.2 y hn (D) a₀ u
      w.property.2.1 hm P.hρ hρ (hd w) hu hz)
  refine (A.childTree_cost d j Y hn (P.pairScore f w y)).trans_le ?_
  rw [← A.childMoves_mean d j Y hn]
  simp_rw [P.pair_child f w y hd hm]
  exact h

omit [Fintype S] [DecidableEq S] in
theorem pair_tree (hd : P.PairDisjoint) (hρ : P.ρ ≤ 7/8)
    {K : ℝ} (hK : 2 * (2 / P.ρ ^ 2 * 304) ≤ K) : P.PairTree f K := by
  intro u
  exact (P.pair_push_tree f u (fun z => P.pair_child_cost f u z hd hρ)).trans
    (mul_le_mul_of_nonneg_right hK (P.pairJ_nonneg f u))

end Endpoint.History.Frame.Draws
end
