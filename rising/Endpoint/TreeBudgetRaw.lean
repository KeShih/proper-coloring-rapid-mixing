import Endpoint.ScoreDiffMask

/-! # Averaging the tree charge over the parent report law -/

namespace Endpoint.JointReport.Draw
open Finset ReportLaw Masks
open scoped Classical
noncomputable section

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : V → Option C) (r : Finset V) (g : Index V C → ℝ) (n : ℕ)

def rawCharge (y : Index V C) : ℝ :=
  ∑ w : W × Fin n, D.mix r y x n w * avg (D.M x w.1) (fun z => g z ^ 2)

theorem rawCharge_nonneg (hρ : 0 < ρ) (hρ' : ρ < 1) (y : Index V C) :
    0 ≤ D.rawCharge x r g n y := by
  obtain ⟨lo,hi⟩ := Thinning.restricted_bounds s ρ x r hρ hρ'.le y
  refine sum_nonneg fun w _ => mul_nonneg ?_ ?_
  · exact mul_nonneg (D.nonneg w.1) (div_nonneg
      (D.U_nonneg x r hρ hρ' _ _ _) (lo.trans hi))
  · exact sum_nonneg fun z _ => mul_nonneg (D.M_nonneg x _ _) (sq_nonneg _)

/-- The report mass cancels the denominator even on zero-mass events,
because all restricted masks then give zero to the same report. -/
theorem rawCharge_sum (hρ : 0 < ρ) (hρ' : ρ < 1) :
    avg (mass s x) (D.rawCharge x r g n) =
      ∑ w : W × Fin n, D.μ w.1 * total (D.U x r w.1) w.2 *
        avg (D.M x w.1) (fun z => g z ^ 2) := by
  rw [avg]
  simp only [rawCharge, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [total, mul_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  unfold mix
  by_cases h : mass s x y = 0
  · simp [h, D.U_mass_support x r hρ hρ' w.1 w.2 y h]
  · rw [← mul_assoc, mul_left_comm, mul_div_cancel₀ _ h]

theorem rawCharge_le (hρ : 0 < ρ) (hρ' : ρ < 1)
    {A U : ℝ} (hA : 0 < A) (_hU0 : 0 ≤ U)
    (hU : ∀ w j, j < n → total (D.U x r w) j ≤ U) :
    let p := fun y => mass s x y / A
    avg p (D.rawCharge x r g n) ≤ n * U * avg p (fun z => g z ^ 2) := by
  have norm (v : Index V C → ℝ) : avg (fun y => mass s x y / A) v =
      avg (mass s x) v / A := by
    simp only [avg, sum_div, div_mul_eq_mul_div]
  dsimp only
  rw [norm, norm, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hA.le
  rw [D.rawCharge_sum x r g n hρ hρ']
  calc
    _ ≤ ∑ w : W × Fin n, D.μ w.1 * U * avg (D.M x w.1) (fun z => g z ^ 2) := by
      exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hU w.1 w.2 w.2.isLt) (D.nonneg w.1))
        (sum_nonneg fun z _ => mul_nonneg (D.M_nonneg x _ _) (sq_nonneg _))
    _ = n * U * avg D.μ (fun w => avg (D.M x w) (fun z => g z ^ 2)) := by
      rw [Fintype.sum_prod_type, avg, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      dsimp only
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = _ := by rw [thinning _ _ _ _ (D.full_avg x)]

end
end Endpoint.JointReport.Draw
