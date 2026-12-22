import Endpoint.TreeBudgetDelta
import Endpoint.TreeBudgetRawBridge

/-! # The parent cost of a tree move, before averaging the original coloring -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.JointReport.Draw
open ReportLaw Masks

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : V → Option C) (r : Finset V)
  (g : Index V C → ℝ) (Z : W → ℝ) (n : ℕ) (regular : Bool)

def treeWeight (A B C₀ q : ℝ) := (n : ℝ) * ((4 * A + 2 * B * q ^ 2) * C₀ * q)

def treePrice (P q : ℝ) (y : Index V C) : ℝ :=
  let p := fun z => mass s x z / ((Reports.legal s x).card : ℝ)
  2 * (P * D.rawCharge x r g n y + 4 * q ^ 2 * D.rawDelta x r g Z n p regular y ^ 2)

theorem treePrice_le (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card < Fintype.card C)
    {B L T U P q K : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hP : 0 ≤ P)
    (hU0 : 0 ≤ U) (hA : 0 < ((Reports.legal s x).card : ℝ))
    (hb : D.Bounds x r Z n regular B L T)
    (hU : ∀ w j, j < n → total (D.U x r w) j ≤ U)
    (hK : 2 * (P * (n * U) + 4 * q ^ 2 * T) ≤ K) :
    let p := fun y => mass s x y / ((Reports.legal s x).card : ℝ)
    avg p (D.treePrice x r g Z n regular P q) ≤ K * avg p (fun z => g z ^ 2) := by
  intro p
  let v := fun z => g z ^ 2
  have hv : 0 ≤ avg p v :=
    sum_nonneg fun y _ => mul_nonneg (div_nonneg
      ((Thinning.restricted_bounds s ρ x r hρ hρ'.le y).1.trans
        (Thinning.restricted_bounds s ρ x r hρ hρ'.le y).2) hA.le) (sq_nonneg _)
  have h₁ := D.rawCharge_le x r g n hρ hρ' hA hU0 hU
  have h₂ := D.rawDelta_le x r hρ hρ' hs g Z n regular hB hT hA hb
  let d := fun y => D.rawDelta x r g Z n p regular y ^ 2
  have he : avg p (D.treePrice x r g Z n regular P q) =
      2 * (P * avg p (D.rawCharge x r g n) + 4 * q ^ 2 * avg p d) := by
    simp only [avg,treePrice,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [d,p]
    ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK hv)
  rw [mul_assoc (2 : ℝ),add_mul,mul_assoc P,mul_assoc (4 * q ^ 2)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hP)
    (mul_le_mul_of_nonneg_left h₂ (by positivity))) (by norm_num)

end Endpoint.JointReport.Draw
