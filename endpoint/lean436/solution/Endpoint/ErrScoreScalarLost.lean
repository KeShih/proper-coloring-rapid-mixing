import Endpoint.ErrScoreScalar

/-! # Restricted means on two assignments sharing a positive mass of reports -/

open Finset
namespace Endpoint.Masks.Parent
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] (P : Parent X Y)
    (r : X → Y → ℝ) (x y : X)

/-- Squared residuals charged only to reports which lose mass on this move. -/
def lostCost :=
  ∑ z, if r y z < r x z then
    P.p x z * P.t x z * (P.e z - P.meanRestricted x) ^ 2 else 0

lemma lostCost_nonneg : 0 ≤ P.lostCost r x y :=
  sum_nonneg fun z _ => ite_nonneg
    (mul_nonneg (mul_nonneg (P.p_nonneg x z) (P.t_nonneg x z)) (sq_nonneg _)) le_rfl

private def residual (z : Y) :=
  if r y z < r x z then P.e z - P.meanRestricted x else P.meanRestricted y - P.e z

private lemma residual_identity (z : Y) :
    |r x z - r y z| * P.residual r x y z =
      r x z * (P.e z - P.meanRestricted x) - r y z * (P.e z - P.meanRestricted y) +
      min (r x z) (r y z) * (P.meanRestricted x - P.meanRestricted y) := by
  unfold residual
  by_cases h : r y z < r x z
  · rw [if_pos h, abs_of_pos (sub_pos.mpr h), min_eq_right h.le]
    ring
  rw [if_neg h, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)),
    min_eq_left (le_of_not_gt h)]
  ring

private lemma scaled_center (a : X → ℝ)
    (hle : ∀ u z, r u z ≤ P.p u z * P.t u z)
    (heq : ∀ u z, r u z = a u * (P.p u z * P.t u z))
    (hx : 0 < ∑ z, r x z) :
    ∑ z, r x z * (P.e z - P.meanRestricted x) = 0 := by
  have hp : 0 < avg (P.p x) (P.t x) := hx.trans_le (sum_le_sum fun z _ => hle x z)
  simp_rw [heq, mul_assoc (a x), ← mul_sum]
  suffices h : ∑ z, P.p x z * P.t x z * (P.e z - P.meanRestricted x) = 0 by
    rw [h,mul_zero]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [sub_eq_zero, meanRestricted]
  unfold avg at hp ⊢
  rw [mul_div_cancel₀ _ hp.ne']
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

private lemma residual_cost
    (hr : ∀ u z, 0 ≤ r u z) (hle : ∀ u z, r u z ≤ P.p u z * P.t u z) :
    avg (fun z => |r x z - r y z|) (fun z => P.residual r x y z ^ 2) ≤
      P.lostCost r x y + P.lostCost r y x := by
  unfold lostCost avg residual
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  dsimp only
  rcases lt_trichotomy (r y z) (r x z) with h|h|h
  · rw [if_pos h, if_pos h, if_neg h.not_gt, abs_of_pos (sub_pos.mpr h), add_zero]
    exact mul_le_mul_of_nonneg_right
      ((sub_le_self _ (hr y z)).trans (hle x z)) (sq_nonneg _)
  · simp [h]
  · rw [if_neg h.not_gt, if_neg h.not_gt, if_pos h,
      abs_sub_comm, abs_of_pos (sub_pos.mpr h), zero_add, sub_sq_comm (P.meanRestricted y)]
    exact mul_le_mul_of_nonneg_right
      ((sub_le_self _ (hr x z)).trans (hle y z)) (sq_nonneg _)

/-- Apply Cauchy once to the signed residual on lost and gained reports. -/
theorem lost_comparison (a : X → ℝ)
    (hr : ∀ u z, 0 ≤ r u z) (hle : ∀ u z, r u z ≤ P.p u z * P.t u z)
    (heq : ∀ u z, r u z = a u * (P.p u z * P.t u z))
    {c : ℝ} (hc : 0 < c) (hcommon : c ≤ ∑ z, min (r x z) (r y z)) :
    c ^ 2 * (P.meanRestricted x - P.meanRestricted y) ^ 2 ≤
      (∑ z, |r x z - r y z|) * (P.lostCost r x y + P.lostCost r y x) := by
  have hx := P.scaled_center r x a hle heq
    ((hc.trans_le hcommon).trans_le (sum_le_sum fun z _ => min_le_left _ _))
  have hy := P.scaled_center r y a hle heq
    ((hc.trans_le hcommon).trans_le (sum_le_sum fun z _ => min_le_right _ _))
  have he : avg (fun z => |r x z - r y z|) (P.residual r x y) =
      (∑ z, min (r x z) (r y z)) * (P.meanRestricted x - P.meanRestricted y) := by
    simp only [avg, residual_identity, sum_add_distrib, sum_sub_distrib, hx, hy,
      sub_self, zero_add, ← sum_mul]
  have h := avg_sq (p := fun z => |r x z - r y z|) (fun _ => abs_nonneg _)
    (P.residual r x y)
  rw [he, mul_pow] at h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hcommon 2)
    (sq_nonneg _)).trans (h.trans (mul_le_mul_of_nonneg_left
      (P.residual_cost r x y hr hle) (sum_nonneg fun _ _ => abs_nonneg _)))

theorem lost_bound_sharp (a : X → ℝ)
    (hr : ∀ u z, 0 ≤ r u z) (hle : ∀ u z, r u z ≤ P.p u z * P.t u z)
    (heq : ∀ u z, r u z = a u * (P.p u z * P.t u z))
    {c C k q : ℝ} (hc : 0 < c) (hcommon : c ≤ ∑ z, min (r x z) (r y z))
    (hvar : ∑ z, |r x z - r y z| ≤ C * k / q) :
    (P.meanRestricted x - P.meanRestricted y)^2 ≤
      (C / c^2) * (k / q) * (P.lostCost r x y + P.lostCost r y x) := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
  refine (P.lost_comparison r x y a hr hle heq hc hcommon).trans
    ((mul_le_mul_of_nonneg_right hvar
      (add_nonneg (P.lostCost_nonneg r x y) (P.lostCost_nonneg r y x))).trans_eq ?_)
  rw [← mul_assoc (c^2), ← mul_assoc (c^2), mul_div_cancel₀ _ (sq_pos_of_pos hc).ne']
  ring

theorem lost_bound (a : X → ℝ)
    (hr : ∀ u z, 0 ≤ r u z) (hle : ∀ u z, r u z ≤ P.p u z * P.t u z)
    (heq : ∀ u z, r u z = a u * (P.p u z * P.t u z))
    {c C k q : ℝ} (hc : 0 < c) (hcommon : c ≤ ∑ z, min (r x z) (r y z))
    (hvar : ∑ z, |r x z - r y z| ≤ C * k / q) :
    (P.meanRestricted x - P.meanRestricted y)^2 ≤
      (2 * C / c^2) * (k / q) * (P.lostCost r x y + P.lostCost r y x) := by
  have hd : ∑ z, |r x z - r y z| ≤ (2 * C) * k / q := by
    rw [mul_assoc, mul_div_assoc]
    linarith only [hvar, show 0 ≤ ∑ z, |r x z - r y z| from sum_nonneg fun _ _ => abs_nonneg _]
  exact P.lost_bound_sharp r x y a hr hle heq hc hcommon hd

end
end Endpoint.Masks.Parent
