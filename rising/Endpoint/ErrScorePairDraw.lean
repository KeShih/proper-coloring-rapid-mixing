import Endpoint.ErrScorePairKernel
import Endpoint.ErrScorePairLocal
import Endpoint.ErrScorePairSymmetry

/-! # The pair kernel of restricted masks on a single assignment -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section
namespace Endpoint.JointReport.Draw
open ReportLaw Masks

variable {V C W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype W] {s : Finset V} {ρ : ℝ} (D : Draw s ρ W)
    (x : V → Option C) (r : Finset V) (a : ℝ)

/-- The joint draws can be swapped without changing their distribution. -/
def SwapInvariant : Prop :=
  ∀ f : Finset V → Finset V → ℝ,
    avg D.μ (fun w => f (D.R w 0) (D.R w 1)) = avg D.μ (fun w => f (D.R w 1) (D.R w 0))

def pairK (z y : Index V C) : ℝ :=
  avg D.μ (fun w => D.U x r w 0 z / a * (D.U x r w 1 y / Fintype.card C))

theorem pairK_symm (hs : D.SwapInvariant) (z y : Index V C) :
    D.pairK x r a z y = D.pairK x r a y z := by
  refine (hs (fun u v => Thinning.restrictedMass s ρ x r u z / a *
    (Thinning.restrictedMass s ρ x r v y / Fintype.card C))).trans ?_
  unfold pairK U
  refine sum_congr rfl fun w _ => ?_
  dsimp
  ring

theorem pairK_nonneg (hρ : 0 < ρ) (hρ' : ρ < 1) (ha : 0 ≤ a) (z y : Index V C) :
    0 ≤ D.pairK x r a z y :=
  sum_nonneg fun w _ => mul_nonneg (D.nonneg w)
    (mul_nonneg (div_nonneg (D.U_nonneg x r hρ hρ' w 0 z) ha)
      (div_nonneg (D.U_nonneg x r hρ hρ' w 1 y) (Nat.cast_nonneg _)))

theorem pairK_support (hρ : 0 < ρ) (hρ' : ρ < 1) (z y : Index V C)
    (h : mass s x z / a = 0) : D.pairK x r a z y = 0 := by
  rcases div_eq_zero_iff.mp h with h|h
  · simp [pairK,avg, D.U_mass_support x r hρ hρ' _ 0 z h]
  · simp [pairK,avg,h]

theorem pairK_row (hρ : 0 < ρ) (hρ' : ρ < 1) (ha : 0 ≤ a)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ w, ∑ y, D.U x r w 1 y ≤ M * Fintype.card C)
    (z : Index V C) : ∑ y, D.pairK x r a z y ≤ M * (mass s x z / a) := by
  unfold pairK avg
  rw [sum_comm]
  refine le_trans (b := ∑ w, D.μ w * (D.U x r w 0 z / a * M)) ?_ ?_
  · refine sum_le_sum fun w _ => ?_
    rw [← mul_sum, ← mul_sum, ← sum_div]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg (D.U_nonneg x r hρ hρ' w 0 z) ha))
      (D.nonneg w)
    by_cases h : Fintype.card C = 0
    · simpa [h] using hM
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (hb w)
  · have h := ((Thinning.restricted_bounds s ρ x r hρ hρ'.le z).2)
    rw [← D.restricted_avg x r 0] at h
    refine le_trans (b := avg D.μ (fun w => D.U x r w 0 z) / a * M) ?_ ?_
    · simp only [avg,sum_div,sum_mul, mul_div_assoc, mul_assoc, le_refl]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h ha) hM

theorem pairH_eq (ha : 0 < a) (e : Index V C → ℝ) (z : Index V C) :
    D.pairH x r e z =
      compareScore (D.pairK x r a) (fun u => mass s x u / a) e z := by
  simp only [pairH,compareScore,pairK,avg,mul_sum,sum_div,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
  by_cases h : mass s x z = 0
  · simp [h]
  · field_simp

theorem pairH_zero (hρ : 0 < ρ) (hρ' : ρ < 1)
    (e : Index V C → ℝ) (z : Index V C) (h : ratio x r s ρ z = 0) :
    D.pairH x r e z = 0 := by
  unfold ratio at h
  rcases div_eq_zero_iff.mp h with h|h
  · simp [pairH,avg,D.U_support x r hρ hρ' _ 0 z h]
  · simp [pairH,avg,h]

end Endpoint.JointReport.Draw
end
