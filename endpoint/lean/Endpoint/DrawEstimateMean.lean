import Endpoint.DrawEstimateProduct
import Endpoint.DrawEstimateBase
import Endpoint.DrawEstimateRaw

/-! # A uniform bound on the eight-term residual -/

open Finset
open scoped Classical

namespace Endpoint.JointReport.Draw
open ReportLaw Thinning Masks

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : V → Option C) (r : Finset V)

noncomputable def residualC (c T : ℝ) := (4 / c)^16 * 9 * T

local notation "q" => (Fintype.card C : ℝ)

theorem mean_eight {c m T : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hm : c * q / 2 ≤ m)
    (ht : Thinning.avg s ρ (fun R => |(∑ y, restrictedMass s ρ x r R y) - m| ^ 16) ≤ T * q^12) :
    Masks.avg D.μ (fun w => remainder (total (D.U x r w))
        (max (total (D.U x r w) 8) (c * q / 2)) 8 ^ 2) ≤ residualC c T / q^4 := by
  let g := fun w j => |total (D.U x r w) j - m| ^ 16
  have hsum (j : ℕ) : Masks.avg D.μ (fun w => g w j) ≤ T * q^12 :=
    (D.restricted_marginal j (fun R => |(∑ y, restrictedMass s ρ x r R y) - m| ^ 16)).trans_le ht
  have hav : Masks.avg D.μ (fun w => ∑ j ∈ range 9, g w j) ≤ 9 * (T * q^12) := by
    simp only [Masks.avg, mul_sum]
    rw [sum_comm]
    exact (sum_le_sum (s := range 9) (fun j _ => hsum j)).trans_eq (by simp)
  calc
    _ ≤ Masks.avg D.μ (fun w => (4/c)^16 * (∑ j ∈ range 9, g w j) / q^16) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (remainder_eight (total (D.U x r w)) hc hq hm) (D.nonneg _)
    _ = (4/c)^16 * Masks.avg D.μ (fun w => ∑ j ∈ range 9, g w j) / q^16 := by
      simp only [Masks.avg, mul_div_assoc', ← sum_div]
      rw [mul_sum]
      exact congrArg (· / q^16) (sum_congr rfl fun w _ => mul_left_comm _ _ _)
    _ ≤ (4/c)^16 * (9 * (T * q^12)) / q^16 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hav (by positivity)) (by positivity)
    _ = _ := by unfold residualC; field_simp

end Endpoint.JointReport.Draw
