import Endpoint.ErrScorePair
import Endpoint.ErrScorePairTreeSum
import Endpoint.TreeBudgetEvent

/-! # Summing the child tree estimates for the disjoint pair score -/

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
  (w : A.Chosen d j good)

local notation "B" => (A.endFrame d j (Sigma.fst (Subtype.val w)))
local notation "v" => (j (Subtype.val (Sigma.snd (Subtype.val w))))
local notation "D" => (P.D w)
local notation "R" => (SimpleGraph.neighborFinset (Frame.graph (A.endFrame d j (Sigma.fst (Subtype.val w)))) (j (Subtype.val (Sigma.snd (Subtype.val w)))))
local notation "X" y:arg => (A.childSpace d j (snoc (Sigma.fst (Subtype.val w)) (Sigma.snd (Subtype.val w)) (some y)))

def pairPriceAt (y : Index V C) (τ : V → C) : ℝ :=
  (D).pairPrice (slotAt w τ) R (P.raw f w).e y

omit [Fintype S] [DecidableEq S] in
theorem pair_price_push (y : Index V C) :
    (B).eventMass v (some y) * finE (X y) (P.pairPriceAt f w y) =
      finE (B).space (fun σ => (B).prob v (some y) σ * P.pairPriceAt f w y σ) := by
  rw [A.childSpace_snoc d j w.val.1 w.val.2,
    ← (B).eventMass_push d v (some y) (P.pairPriceAt f w y)]
  simp only [pairPriceAt, slotAt_outcome]

omit [Fintype S] [DecidableEq S] in
theorem pair_price_integral :
    (∑ y, (B).eventMass v (some y) * finE (X y) (P.pairPriceAt f w y)) =
      P.pairJ f w := by
  simp_rw [P.pair_price_push f w]
  refine Eq.trans (b := avg (P.raw f w).μ (fun σ =>
    avg ((P.raw f w).p σ) (fun z => P.pairPriceAt f w z σ.val))) ?_ ?_
  · unfold avg finE
    rw [← sum_div, sum_comm]
    change _ = ∑ σ : ↥(B).space, 1 / ((B).space.card : ℝ) *
      ∑ z, (B).likelihood v z σ.val * P.pairPriceAt f w z σ.val
    simp only [← mul_sum, prob, if_pos w.property.2.2, div_eq_inv_mul, mul_one]
    rw [sum_coe_sort (B).space (fun τ => ∑ z, (B).likelihood v z τ * P.pairPriceAt f w z τ)]
  · unfold pairJ
    refine sum_congr rfl fun σ _ => congrArg ((P.raw f w).μ σ * ·) ?_
    have hp : (P.raw f w).p σ = fun z =>
        ReportLaw.mass ((B).original v) (slotAt w σ.val) z /
          (availCard (B).graph (B).palette σ.val v : ℝ) := by
      funext z
      exact chance_eq _ _ _ _ _ _ _
    dsimp only
    rw [hp]
    exact (D).pairPrice_sum (slotAt w σ.val) R _ P.hρ P.small
      (Nat.cast_pos.mpr (availCard_pos σ.property v)) (P.raw f w).e

omit [Fintype S] [DecidableEq S] in
theorem pair_push_tree {K : ℝ}
    (he : ∀ y, (B).eventMass v (some y) ≠ 0 →
      A.eventTree d j w.val.1 w.val.2 (some y) (P.pairScore f w y) ≤
        K * finE (X y) (P.pairPriceAt f w y)) :
    (∑ y, (B).eventMass v (some y) *
      A.eventTree d j w.val.1 w.val.2 (some y) (P.pairScore f w y)) ≤ K * P.pairJ f w := by
  rw [← P.pair_price_integral f w, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm K]
  by_cases hm : (B).eventMass v (some y) = 0
  · rw [hm, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (he y hm) ((B).eventMass_nonneg _ _)

end Endpoint.History.Frame.Draws
end
