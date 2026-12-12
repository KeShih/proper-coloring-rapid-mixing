import Endpoint.ScoreExceptional

/-! # A common center for restricted report means -/

open Finset
namespace Endpoint.Masks.Parent
noncomputable section

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
  (P : Parent X Y)

/-- Conditional mean for the restricted reports. The zero-mass row has value zero. -/
def meanRestricted (x : X) :=
  avg (P.p x) (fun y => P.t x y * P.e y) / avg (P.p x) (P.t x)

def dispersion (x : X) :=
  if P.regular x then avg (P.p x) (fun y => P.t x y * (P.e y - P.meanRestricted x)^2) else 0

def clipped (χ : X → ℝ) (x : X) := χ x * P.meanRestricted x

def centeredVar (χ : X → ℝ) :=
  avg P.μ (fun x => (P.clipped χ x - avg P.μ (P.clipped χ))^2)

lemma dispersion_nonneg (x : X) : 0 ≤ P.dispersion x := by
  exact ite_nonneg (sum_nonneg fun y _ => mul_nonneg (P.p_nonneg x y)
    (mul_nonneg (P.t_nonneg x y) (sq_nonneg _))) le_rfl

variable {P} {L : P.Lift S} (b : Cutoff L) (χ : X → ℝ)

/-- The cutoff for each restricted report is one wherever the common
center is clipped. A report with zero probability has no effect. -/
structure Cutoff.Covers : Prop where
  lower : ∀ x, 0 ≤ χ x
  upper : ∀ x, χ x ≤ 1
  off : ∀ x, ¬ P.regular x → χ x = 0
  full : ∀ x y, χ x ≠ 1 → 0 < P.p x y → 0 < P.t x y → b.π x y = 1

private lemma sq_clip {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (e h : ℝ) :
    (e - c*h)^2 ≤ c * (e - h)^2 + (1-c)*e^2 := by
  linear_combination mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hc')) (sq_nonneg h)

private theorem clip_cost (hχ : b.Covers χ) (x : X) :
    avg (P.p x) (fun y => P.t x y * (P.e y - P.clipped χ x)^2) ≤
      P.dispersion x + avg (P.p x) (fun y => P.t x y * b.π x y * P.e y^2) := by
  let R := avg (P.p x) (fun y => P.t x y * (P.e y - P.meanRestricted x)^2)
  have hR : χ x * R ≤ P.dispersion x := by
    unfold dispersion
    split
    · exact mul_le_of_le_one_left (show 0 ≤ R from sum_nonneg fun y _ =>
        mul_nonneg (P.p_nonneg x y) (mul_nonneg (P.t_nonneg x y) (sq_nonneg _)))
        (hχ.upper x)
    · rename_i h
      rw [hχ.off x h,zero_mul]
  refine le_trans ?_ (add_le_add hR le_rfl)
  unfold R avg
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rcases (P.p_nonneg x y).eq_or_lt with hy|hy
  · simp [← hy]
  rcases (P.t_nonneg x y).eq_or_lt with ht|ht
  · simp [← ht]
  have hu : 1 - χ x ≤ b.π x y := by
    by_cases h : χ x = 1
    · rw [h, sub_self]
      exact b.lower x y
    rw [hχ.full x y h hy ht]
    exact sub_le_self _ (hχ.lower x)
  rw [mul_left_comm (χ x), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hy.le
  dsimp only
  rw [mul_assoc (P.t x y), mul_left_comm (χ x), ← mul_add]
  exact mul_le_mul_of_nonneg_left ((sq_clip (hχ.lower x) (hχ.upper x) _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))) ht.le

theorem Cutoff.scalar_split (hχ : b.Covers χ) (hd : P.d = avg P.μ (P.clipped χ)) :
    P.scalarCost ≤ 2 * (avg P.μ P.dispersion + b.U) + 3 * P.centeredVar χ := by
  unfold scalarCost Cutoff.U centeredVar
  unfold avg at hd ⊢
  rw [← sum_add_distrib, mul_sum, mul_sum _ _ (3:ℝ), ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  dsimp only
  rw [← mul_add, mul_left_comm (2:ℝ),mul_left_comm (3:ℝ),← mul_add,← hd]
  apply mul_le_mul_of_nonneg_left _ (P.μ_nonneg x)
  have hreg : (if P.regular x then 0 else P.d ^ 2) ≤ (P.clipped χ x - P.d)^2 := by
    split
    · exact sq_nonneg _
    · rename_i hn
      simp [clipped,hχ.off x hn]
  have hrow : avg (P.p x) (fun y => P.t x y * (P.e y - P.d)^2) ≤
      2 * avg (P.p x) (fun y => P.t x y * (P.e y - P.clipped χ x)^2) +
        2 * (P.clipped χ x - P.d)^2 := by
    calc
      _ ≤ ∑ y, P.p x y * (2 * (P.t x y * (P.e y - P.clipped χ x)^2) +
              2 * (P.clipped χ x - P.d)^2) := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (P.p_nonneg x y)
        linear_combination
          mul_nonneg (P.t_nonneg x y) (sq_nonneg (P.e y - 2 * P.clipped χ x + P.d)) +
          2 * mul_nonneg (sub_nonneg.mpr (P.t_le x y)) (sq_nonneg (P.clipped χ x - P.d))
      _ = _ := by
        simp only [avg,mul_add,sum_add_distrib,← sum_mul,P.p_sum,one_mul]
        rw [mul_sum]
        exact congrArg (· + 2 * (P.clipped χ x - P.d)^2)
          (sum_congr rfl (fun y _ => mul_left_comm _ _ _))
  have hc := clip_cost b χ hχ x
  unfold avg at hc hrow
  linarith only [hrow, hreg, hc]

/-- The common center costs at most a constant times the sum of the
disjoint-mask comparison and the exceptional second moment. -/
theorem Cutoff.scalar_bound (hχ : b.Covers χ) (hd : P.d = avg P.μ (P.clipped χ))
    {K J : ℝ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hdisp : avg P.μ P.dispersion ≤ K * J)
    (hvar : P.centeredVar χ ≤ K * (J + b.U)) :
    P.scalarCost ≤ (5 * K + 2) * (J + b.U) := by
  refine (b.scalar_split χ hχ hd).trans ?_
  linear_combination 2*hdisp + 3*hvar + 2*hJ + 2*mul_nonneg hK b.U_nonneg

end
end Endpoint.Masks.Parent
