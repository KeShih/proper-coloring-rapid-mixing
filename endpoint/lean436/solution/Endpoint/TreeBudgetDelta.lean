import Endpoint.ScoreParent

/-! # The base-report correction in the tree estimate -/

open Finset
open scoped Classical
noncomputable section

namespace Endpoint.JointReport.Draw
open ReportLaw Thinning

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : V → Option C) (r : Finset V)

def rawDelta (g : Index V C → ℝ) (Z : W → ℝ) (n : ℕ)
    (p : Index V C → ℝ) (regular : Bool) (y : Index V C) : ℝ :=
  if regular then Masks.correction p (D.K x r g Z n) g base y else 0

/-- The correction vanishes off the regular region. On that region
its second moment is controlled by the residual product bound. -/
theorem rawDelta_le (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card < Fintype.card C)
    (g : Index V C → ℝ) (Z : W → ℝ) (n : ℕ) (regular : Bool)
    {B L T A : ℝ} (_hB : 0 ≤ B) (hT : 0 ≤ T) (hA : 0 < A)
    (hb : D.Bounds x r Z n regular B L T) :
    let p := fun y => mass s x y / A
    Masks.avg p (fun y => D.rawDelta x r g Z n p regular y ^ 2) ≤
      T * Masks.avg p (fun y => g y ^ 2) := by
  intro p
  have hm (y : Index V C) : 0 ≤ mass s x y := by
    obtain ⟨hl, hu⟩ := restricted_bounds s ρ x r hρ hρ'.le y
    exact hl.trans hu
  have hg : 0 ≤ Masks.avg (mass s x) (fun y => g y ^ 2) :=
    sum_nonneg fun y _ => mul_nonneg (hm y) (sq_nonneg _)
  have hav (f : Index V C → ℝ) : Masks.avg p f = Masks.avg (mass s x) f / A := by
    simp only [Masks.avg, p, sum_div, div_mul_eq_mul_div]
  by_cases hr : regular
  · have hm0 : 0 < mass s x base := base_positive x hs
    have hp : 0 < p base := div_pos hm0 hA
    simp only [rawDelta, hr, if_true]
    rw [Masks.correction_second _ _ _ _ hp.ne', hav, hav, hav, ← sub_div, div_pow]
    apply (div_le_iff₀ hp).mpr
    apply (div_le_iff₀ (pow_pos hA 2)).mpr
    refine (Masks.reconstruction_sq _ _ g _ _ Z n (D.full_avg x)
      (D.U_mass_support x r hρ hρ') D.nonneg (D.M_nonneg x) hb.full).trans ?_
    rw [mul_right_comm L]
    refine (mul_le_mul_of_nonneg_right ((hb.residual hr).trans
      (mul_le_mul_of_nonneg_left (restricted_bounds s ρ x r hρ hρ'.le base).2 hT)) hg).trans_eq ?_
    unfold p
    field_simp
  · rw [hav (fun y => g y ^ 2)]
    simp only [rawDelta, if_neg hr, zero_pow (by decide : 2 ≠ 0)]
    simpa only [Masks.avg, mul_zero, sum_const_zero] using mul_nonneg hT (div_nonneg hg hA.le)

end Endpoint.JointReport.Draw
end
