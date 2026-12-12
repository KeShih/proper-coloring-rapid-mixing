import Endpoint.TreeBudgetPoint

/-! # An integrated bound for one child with a fixed report -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.JointReport.Draw
open ReportLaw Masks ScoreDiff

variable {V C W X T : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] [Fintype X] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : X → V → Option C) (r : Finset V)
  (y : Index V C) (g ℓ : Index V C → ℝ) (Z : X → W → ℝ) (n : ℕ) (M : Moves X T)
  (regular : X → Bool)

theorem child_price (a : X)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (h : ∀ i v, (tests y v).check (x i v) = true)
    {A B C₀ q : ℝ} (hr : M.Reversible) (hℓ : ∀ z, 0 < ℓ z)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (he : ∀ w, D.mix r y (x a) n w ≠ 0 →
      M.Estimates (D.full x w.1) ℓ (D.mult x r Z n w) q C₀ A B)
    (hk : ∀ i t, t ∈ M.trees i → M.k i t = 0 ∨ 1 ≤ M.k i t)
    (hcount : ∀ i, ∑ t ∈ M.trees i, M.k i t ≤ q ^ 2) :
    let p := fun i z => mass s (x i) z / ((Reports.legal s (x i)).card : ℝ)
    M.cost (fun i => D.H (x i) r g (Z i) n (p i) (regular i) y) ≤
    M.law.mean (fun i => D.treePrice (x i) r g (Z i) n (regular i)
      (treeWeight n A B C₀ q) q y) := by
  intro p
  have heq (i : X) (w : W) (j : ℕ) :
      D.U (x i) r w j y / mass s (x i) y = D.U (x a) r w j y / mass s (x a) y :=
    (Thinning.restricted_ratios s ρ _ r (D.R w j) y (h i)).1.trans
      (Thinning.restricted_ratios s ρ _ r (D.R w j) y (h a)).1.symm
  refine (D.H_cost_tree x r y g ℓ Z n M (x a) p regular hρ hρ' heq hr hℓ hA hB hC he hk hcount).trans_eq ?_
  rw [D.charge_eq_raw x r y g n M (x a) heq]
  simp only [Insertion.Law.mean, Insertion.Law.second, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [treePrice,treeWeight,delta,rawDelta,p]
  ring

end Endpoint.JointReport.Draw
