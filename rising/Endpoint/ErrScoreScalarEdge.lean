import Endpoint.ErrScoreScalar

/-! # The change of the clipped score on one inversion -/

open Finset
namespace Endpoint.Masks.Parent
noncomputable section

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
  {P : Parent X Y} {L : P.Lift S} (b : Cutoff L) (χ : X → ℝ)

def Cutoff.row (x : X) := avg (P.p x) (fun y => P.t x y * b.π x y * P.e y ^ 2)

lemma Cutoff.row_nonneg (x : X) : 0 ≤ b.row x :=
  sum_nonneg fun y _ => mul_nonneg (P.p_nonneg x y)
    (mul_nonneg (mul_nonneg (P.t_nonneg x y) (b.lower x y)) (sq_nonneg _))

theorem Cutoff.mean_sq {c : ℝ} (hc : 0 < c) (x : X)
    (hB : c ≤ avg (P.p x) (P.t x))
    (hπ : ∀ z, 0 < P.p x z → 0 < P.t x z → b.π x z = 1) :
    P.meanRestricted x ^ 2 ≤ b.row x / c := by
  let p : Y → ℝ := fun y => P.p x y * P.t x y
  have hp (y) : 0 ≤ p y := mul_nonneg (P.p_nonneg x y) (P.t_nonneg x y)
  have hu : b.row x = avg p (fun y => P.e y ^ 2) := by
    refine sum_congr rfl fun y _ => ?_
    dsimp only [p]
    rcases (P.p_nonneg x y).eq_or_lt with h|h
    · simp [← h]
    rcases (P.t_nonneg x y).eq_or_lt with t|t
    · simp [← t]
    rw [hπ y h t,mul_one,mul_assoc]
  have hn : avg (P.p x) (fun y => P.t x y * P.e y) = avg p P.e :=
    sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have hsum : 0 < ∑ i, p i := hc.trans_le hB
  rw [meanRestricted,hn,div_pow]
  refine le_trans ?_ (div_le_div_of_nonneg_left (b.row_nonneg x) hc hB)
  rw [hu]
  change _ / (∑ i, p i)^2 ≤ _ / (∑ i, p i)
  rw [div_le_div_iff₀ (by positivity) hsum]
  linear_combination mul_le_mul_of_nonneg_right (avg_sq hp P.e) hsum.le

private lemma capped {a b x y : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (a*x - b*y)^2 ≤ 2 * ((a-b)^2*x^2 + (x-y)^2) := by
  have h := mul_nonneg (sub_nonneg.mpr (show b^2 ≤ 1 by nlinarith)) (sq_nonneg (x-y))
  linear_combination 2*h + sq_nonneg ((a-b)*x - b*(x-y))

/-- The common denominator is q. The first term is charged to the
endpoint with larger cutoff and the second to the lost reports. -/
theorem Cutoff.clipped_edge (hχ : b.Covers χ) {c q D k M L₁ : ℝ} (hc : 0 < c)
    (hq : 0 < q) (hk : 0 < k) (hM : 0 ≤ M) (hL : 0 ≤ L₁)
    (x y : X) (hxy : χ y ≤ χ x) (hlip : χ x - χ y ≤ D * k / q)
    (hπ : χ y < χ x → ∀ z, 0 < P.p x z → 0 < P.t x z → b.π x z = 1)
    (hB : 0 < χ x → c ≤ avg (P.p x) (P.t x))
    (hlost : 0 < χ y →
      (P.meanRestricted x - P.meanRestricted y)^2 ≤ M * (k/q) * L₁) :
    (P.clipped χ x - P.clipped χ y)^2 / k ≤
      (2 * D^2 / (c * q^2)) * (k * b.row x) + (2 * M / q) * L₁ := by
  have hv : (χ x - χ y)^2 * P.meanRestricted x ^ 2 ≤
      (D*k/q)^2 * (b.row x / c) := by
    rcases hxy.eq_or_lt with h|h
    · rw [h,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
      exact mul_nonneg (sq_nonneg _) (div_nonneg (b.row_nonneg _) hc.le)
    · exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr h.le) hlip _)
        (b.mean_sq hc x (hB (lt_of_le_of_lt (hχ.lower y) h)) (hπ h)) (sq_nonneg _) (sq_nonneg _)
  have hm : (P.clipped χ x - P.clipped χ y)^2 ≤
      2 * ((D*k/q)^2 * (b.row x / c) + M*(k/q)*L₁) := by
    rcases (hχ.lower y).eq_or_lt with h|h
    · unfold clipped
      rw [← h,zero_mul,sub_zero,mul_pow]
      rw [← h,sub_zero] at hv
      have hm := mul_nonneg (mul_nonneg hM (div_nonneg hk.le hq.le)) hL
      linarith only [hv,hm,mul_nonneg (sq_nonneg (χ x)) (sq_nonneg (P.meanRestricted x))]
    · exact (capped (hχ.lower y) (hχ.upper y)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hv (hlost h)) (by norm_num))
  exact (div_le_div_of_nonneg_right hm hk.le).trans_eq (by field_simp)

end
end Endpoint.Masks.Parent
