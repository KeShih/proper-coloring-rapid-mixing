import Endpoint.TreeBudgetResidual
import Endpoint.TreeBudgetParent
import Endpoint.TreeBudgetEstScalar

/-! # Uniform coefficients in the conditional tree estimate -/

open Finset
noncomputable section

namespace Endpoint.History.Frame
open JointReport Thinning

def restrictedConstant (ρ : ℝ) :=
  (1 + 2 / ρ ^ 2) + 2 * (4 / ρ ^ 2 + 4 / ρ ^ 3)

def treeConstant (c ρ : ℝ) : ℝ :=
  let P := Masks.multiplierConst (c/2) (restrictedConstant ρ) 8
  2 * (Draw.treeWeight 8 (P^2) (P^2) 304 1 * (8 * restrictedConstant ρ) +
    4 * Draw.correctionC c (momentConstant ρ))

lemma restrictedConstant_nonneg {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ restrictedConstant ρ := by unfold restrictedConstant; positivity

lemma restrictedConstant_ge {ρ : ℝ} (hρ : 0 < ρ) :
    1 + 2 / ρ ^ 2 ≤ restrictedConstant ρ :=
  le_add_of_nonneg_right (by positivity)

theorem treeConstant_eq {q : ℝ} (hq : 0 < q) (c ρ : ℝ) :
    let P := Masks.multiplierConst (c/2) (restrictedConstant ρ) 8
    2 * (Draw.treeWeight 8 ((P / q)^2) ((P / q^2)^2) 304 q *
      (↑(8 : ℕ) * (restrictedConstant ρ * q)) +
      4 * q ^ 2 * (Draw.correctionC c (momentConstant ρ) / q ^ 2)) =
    treeConstant c ρ := by
  simp only [treeConstant,Draw.treeWeight,Nat.cast_ofNat]
  field_simp

end Endpoint.History.Frame
