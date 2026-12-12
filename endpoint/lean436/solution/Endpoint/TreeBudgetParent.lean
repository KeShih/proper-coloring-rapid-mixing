import Endpoint.TreeBudgetEvent

/-! # Summing tree costs over the report law of a selected site -/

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
theorem event_est (hP : P.DisjointReads)
    {U T L : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (he : (B).eventMass v (some y) ≠ 0 → P.passedEstimate w y U T L) :
    let p := Draw.treeWeight P.n U T L q
    (B).eventMass v (some y) *
      A.eventTree d j w.val.1 w.val.2 (some y) (P.localH f w y) ≤
    finE (B).space (fun σ => (B).prob v (some y) σ * P.price f w y p σ) := by
  intro p
  have ho (σ : V → C) : P.price f w y p σ =
      P.price f w y p (outcome v d (some y) σ) := by
    simp only [price,slotAt_outcome]
  have hp := (B).eventMass_push d v (some y) (P.price f w y p)
  have hh : finE (B).space (fun σ => (B).prob v (some y) σ * P.price f w y p σ) =
      (B).eventMass v (some y) * finE X (P.price f w y p) := by
    rw [A.childSpace_snoc d j w.val.1 w.val.2,← hp]
    refine finE_congr _ fun σ _ => congrArg (_ * ·) (ho σ)
  rw [hh]
  by_cases hm : (B).eventMass v (some y) = 0
  · rw [hm,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (P.child_est f w y hP hm hU hT hL (he hm))
    ((B).eventMass_nonneg _ _)

omit [Fintype S] [DecidableEq S] in
theorem sum_prices (p : ℝ) :
    (∑ z : Index V C,
      finE (B).space (fun σ => (B).prob v (some z) σ * P.price f w z p σ)) =
    avg (P.raw f w).μ (fun σ =>
      avg ((P.raw f w).p σ) (fun z => P.price f w z p σ.val)) := by
  unfold avg finE
  rw [← sum_div,sum_comm]
  change _ = (∑ σ : ↥(B).space, 1 / ((B).space.card : ℝ) *
    ∑ z, (B).likelihood v z σ.val * P.price f w z p σ.val)
  simp only [← mul_sum, prob, if_pos w.property.2.2, div_eq_inv_mul, mul_one]
  rw [sum_coe_sort (B).space (fun τ => ∑ z, (B).likelihood v z τ * P.price f w z p τ)]

omit [Fintype S] [DecidableEq S] in
theorem parent_est (hP : P.DisjointReads)
    {U T L b l u m K : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hK : 2 * (Draw.treeWeight P.n U T L q * (P.n * m) + 4 * q ^ 2 * u) ≤ K)
    (he : ∀ z, (B).eventMass v (some z) ≠ 0 → P.passedEstimate w z U T L)
    (ht : ∀ σ : ↥(B).space, ∀ r i, i < P.n →
      total ((D).U (slotAt w σ.val) R r) i ≤ m)
    (hbound : ∀ σ : ↥(B).space,
      let x := slotAt w σ.val
      (D).Bounds x R (P.Z w x) P.n (P.reg w x) b l u) :
    (∑ z, (B).eventMass v (some z) *
      A.eventTree d j w.val.1 w.val.2 (some z) (P.localH f w z)) ≤ K * (P.raw f w).loss := by
  refine le_trans (sum_le_sum (fun z _ => P.event_est f w z hP hU hT hL (he z))) ?_
  rw [P.sum_prices f w, Parent.loss, avg, avg, mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm K]
  apply mul_le_mul_of_nonneg_left _ ((P.raw f w).μ_nonneg σ)
  have hp : (P.raw f w).p σ =
      fun z => ReportLaw.mass ((B).original v) (slotAt w σ.val) z /
        ((Reports.legal ((B).original v) (slotAt w σ.val)).card : ℝ) := by
    funext z
    change chance ((B).original v) ((B).memo v) (B).graph (B).palette v z σ.val = _
    rw [chance_eq,availCard,avail_eq _ _ _ _ _ ((B).sub v) ((B).legal v w.property.2.2)]
    rfl
  have hA : 0 < ((Reports.legal ((B).original v) (slotAt w σ.val)).card : ℝ) := by
    have h : 0 < availCard (B).graph (B).palette σ.val v := availCard_pos σ.property v
    rw [availCard,avail_eq _ _ _ _ _ ((B).sub v) ((B).legal v w.property.2.2)] at h
    exact Nat.cast_pos.mpr h
  rw [hp]
  exact (D).treePrice_le _ R (P.raw f w).g _ _ _ P.hρ P.small ((B).slack v)
    hb hu (by unfold Draw.treeWeight; positivity) hm hA (hbound σ) (ht σ) hK

end Endpoint.History.Frame.Draws
