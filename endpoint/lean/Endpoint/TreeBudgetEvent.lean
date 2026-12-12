import Endpoint.HistoryCov
import Endpoint.TreeBudgetMoves
import Endpoint.TreeBudgetLift
import Endpoint.TreeBudgetCost
import Endpoint.ScoreSlots

/-! # Pulling a conditional child estimate back to the original report experiment -/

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

def slotAt (τ : V → C) := slots ((B).memo v) (B).graph v τ

omit [Fintype S] [DecidableEq S] in
theorem slotAt_outcome (τ : V → C) :
    slotAt w (outcome v d (some y) τ) = slotAt w τ := by
  funext k
  by_cases hk : (B).graph.Adj v k
  · simp [slotAt,slots,hk,outcome,Erasure.project,recolor,hk.ne.symm]
  · simp [slotAt,slots,hk]

def price (p : ℝ) (τ : V → C) :=
  let x := slotAt w τ
  (D).treePrice x R (P.raw f w).g (P.Z w x) P.n (P.reg w x) p q y

def passedEstimate (U T L : ℝ) : Prop :=
  ∀ (hn : (X).Nonempty) (a : ↥X), ∀ m, (D).mix R y (slotAt w a.val) P.n m ≠ 0 →
    let x := fun i : ↥X => slotAt w i.val
    (A.childMoves d j Y hn).Estimates ((D).full x m.1) ScoreSlots.length
      ((D).mult x R (fun i => P.Z w (x i)) P.n m) q L U T

omit [Fintype S] [DecidableEq S] in
theorem slotAt_pass (hm : (B).eventMass v (some y) ≠ 0)
    (a : ↥X) (k : V) : (tests y k).check (slotAt w a.val k) = true := by
  obtain ⟨σ,hσ,ho⟩ := A.lift_child d j (Sigma.fst (Subtype.val w)) (Sigma.snd (Subtype.val w)) y hm a
  rw [← ho,slotAt_outcome]
  by_contra hn
  apply hσ
  rw [likelihood,chance_eq,ReportLaw.mass,if_neg (fun h => hn (h k)),zero_div]

omit [Fintype S] [DecidableEq S] in
theorem localH_child (hP : P.DisjointReads) (hm : (B).eventMass v (some y) ≠ 0)
    (a : ↥X) :
    let x := slotAt w a.val
    let p := fun z => ReportLaw.mass ((B).original v) x z /
      ((Reports.legal ((B).original v) x).card : ℝ)
    P.localH f w y a.val =
      (D).H x R (P.raw f w).g (P.Z w x) P.n p (P.reg w x) y := by
  dsimp only
  obtain ⟨σ,hσ,ho⟩ := A.lift_child d j (Sigma.fst (Subtype.val w)) (Sigma.snd (Subtype.val w)) y hm a
  rw [← ho,← P.localH_represents f hP w y σ hσ]
  rfl

omit [Fintype S] [DecidableEq S] in
theorem child_est (hP : P.DisjointReads) (hm : (B).eventMass v (some y) ≠ 0)
    {U T L : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (he : P.passedEstimate w y U T L) :
    A.eventTree d j (Sigma.fst (Subtype.val w)) (Sigma.snd (Subtype.val w)) (some y) (P.localH f w y) ≤
      finE X (P.price f w y (Draw.treeWeight P.n U T L q)) := by
  unfold eventTree childTree
  rcases (X).eq_empty_or_nonempty with h|hn
  · simp [h,finE]
  obtain ⟨a,ha⟩ := hn
  let a₀ : ↥X := ⟨a,ha⟩
  have hn : (X).Nonempty := ⟨a,ha⟩
  let M := A.childMoves d j Y hn
  let x := fun i : ↥X => slotAt w i.val
  have h := (D).child_price x R y (P.raw f w).g ScoreSlots.length
    (fun i => P.Z w (x i)) P.n M (fun i => P.reg w (x i)) a₀ P.hρ P.small
    (slotAt_pass w y hm) (A.childMoves_reversible d j Y hn)
    ScoreSlots.length_pos hU hT hL (he hn a₀) (A.childMoves_k d j Y hn)
    (A.childMoves_count d j Y hn)
  refine (A.childTree_cost d j Y hn (P.localH f w y)).trans_le ?_
  rw [← A.childMoves_mean d j Y hn]
  simp_rw [P.localH_child f w y hP hm]
  exact h

end Endpoint.History.Frame.Draws
