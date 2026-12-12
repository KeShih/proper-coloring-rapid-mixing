import Endpoint.Masks

/-!
# Weighted cost of the reconstructed mask score

Pointwise estimates under arbitrary joint draws, including zero raw masses.
The same constants apply when the masks are dependent.
-/

namespace Endpoint.Masks
open Finset
noncomputable section

variable {Y W X : Type*} [Fintype Y] [Fintype W] [Fintype X]

def multiplier (u : ℕ → Y → ℝ) (Z : ℝ) (j : ℕ) : ℝ :=
  remainder (total u) Z j / Z

private lemma one_score_sq (μ : W → ℝ) (m g : Y → ℝ) (M : W → Y → ℝ)
    (u : W → ℕ → Y → ℝ) (Z : W → ℝ) (n : ℕ) (y : Y) (t : ℝ)
    (hμ : ∀ w, 0 ≤ μ w) (hm : 0 ≤ m y) (hu : ∀ w j, 0 ≤ u w j y)
    (ht : ∀ j, avg μ (fun w => u w j y) / m y = t) :
    score μ m g M u Z n y ^ 2 / t ≤ n *
      avg μ (fun w => ∑ j ∈ range n,
        u w j y / m y * (avg (M w) g * multiplier (u w) (Z w) j) ^ 2) := by
  let a (w : W) (j : Fin n) := u w j y / m y
  let v (w : W) (j : Fin n) := avg (M w) g * multiplier (u w) (Z w) j
  have ha : ∀ w j, 0 ≤ a w j := fun w j => div_nonneg (hu w j) hm
  have hmean : ∀ j, avg μ (fun w => a w j) = t := by
    intro j
    simpa only [a, avg, sum_div, mul_div_assoc] using ht j
  have hrepr : score μ m g M u Z n y = avg μ (fun w => avg (a w) (v w)) := by
    unfold score
    apply congrArg (avg μ)
    funext w
    unfold term avg a v multiplier
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by unfold avg; ring
  have hv : ∀ w, (∑ j ∈ range n, u w j y / m y *
      (avg (M w) g * multiplier (u w) (Z w) j) ^ 2) =
      avg (a w) (fun j => v w j ^ 2) := by
    intro w
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  simp_rw [hrepr, hv]
  have htn : 0 ≤ t := (ht 0) ▸ div_nonneg
    (sum_nonneg fun w _ => mul_nonneg (hμ w) (hu w 0)) hm
  rcases htn.eq_or_lt with h|h
  · rw [← h, div_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun w _ => mul_nonneg (hμ w)
      (sum_nonneg fun j _ => mul_nonneg (ha w j) (sq_nonneg _)))
  rw [div_le_iff₀ h]
  refine (mask_cauchy μ a v t hμ ha hmean).trans_eq ?_
  rw [Fintype.card_fin]
  ring

private lemma draw_cost (m g M : Y → ℝ) (u : ℕ → Y → ℝ) (Z : ℝ) (n : ℕ)
    (hm : ∀ y, 0 ≤ m y) (hM : ∀ y, 0 ≤ M y) (hu : ∀ j y, 0 ≤ u j y)
    {C : ℝ} (hC : ∀ j < n, total u j * (∑ y, M y) * multiplier u Z j ^ 2 ≤ C) :
    avg m (fun y => ∑ j ∈ range n,
      u j y / m y * (avg M g * multiplier u Z j) ^ 2) ≤
      n * (C * avg M (fun y => g y ^ 2)) := by
  let D := avg M (fun y => g y ^ 2)
  have hD : 0 ≤ D := sum_nonneg fun y _ => mul_nonneg (hM y) (sq_nonneg _)
  change (∑ y, m y * ∑ j ∈ range n, _) ≤ n * (C * D)
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range n, C * D := by
      refine sum_le_sum fun j hj => ?_
      have hu' : 0 ≤ total u j := sum_nonneg fun y _ => hu j y
      calc
        _ ≤ total u j * (avg M g * multiplier u Z j) ^ 2 := by
          unfold total
          rw [sum_mul]
          apply sum_le_sum
          intro y _
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rcases (hm y).eq_or_lt with h|h
          · simpa [← h] using hu j y
          · rw [mul_div_cancel₀ _ h.ne']
        _ ≤ total u j * (((∑ y, M y) * D) * multiplier u Z j ^ 2) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (avg_sq hM g) (sq_nonneg _)) hu'
        _ = total u j * (∑ y, M y) * multiplier u Z j ^ 2 * D := by ring
        _ ≤ C * D := mul_le_mul_of_nonneg_right (hC j (mem_range.mp hj)) hD
    _ = _ := by simp

private lemma avg_scale (p f : X → ℝ) (c : ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma avg_mono {p f g : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

/-- Second-moment part of the approximation estimate. The pointwise bound
on B, full mass and multiplier is applied before marginalising over Q. -/
theorem score_cost (μ : W → ℝ) (m g t : Y → ℝ) (M : W → Y → ℝ)
    (u : W → ℕ → Y → ℝ) (Z : W → ℝ) (n : ℕ)
    (hμ : ∀ w, 0 ≤ μ w) (hm : ∀ y, 0 ≤ m y)
    (hM : ∀ w y, 0 ≤ M w y) (hu : ∀ w j y, 0 ≤ u w j y)
    (ht : ∀ y j, avg μ (fun w => u w j y) / m y = t y)
    (hthin : ∀ y, avg μ (fun w => M w y) = m y)
    {C : ℝ} (hC : ∀ w j, j < n →
      total (u w) j * (∑ y, M w y) * multiplier (u w) (Z w) j ^ 2 ≤ C) :
    avg m (fun y => score μ m g M u Z n y ^ 2 / t y) ≤
      (n : ℝ) ^ 2 * C * avg m (fun y => g y ^ 2) := by
  let b (y : Y) (w : W) := ∑ j ∈ range n,
    u w j y / m y * (avg (M w) g * multiplier (u w) (Z w) j) ^ 2
  calc
    _ ≤ avg m (fun y => n * avg μ (b y)) := avg_mono hm fun y =>
      one_score_sq μ m g M u Z n y (t y) hμ (hm y) (fun w j => hu w j y) (ht y)
    _ = n * avg μ (fun w => avg m (fun y => b y w)) := by
      rw [avg_scale, avg_swap m μ b]
    _ ≤ n * avg μ (fun w => n * (C * avg (M w) (fun y => g y ^ 2))) :=
      mul_le_mul_of_nonneg_left (avg_mono hμ fun w =>
        draw_cost m g (M w) (u w) (Z w) n hm (hM w) (hu w) (hC w)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [avg_scale, avg_scale, thinning μ m _ M hthin]
      ring

/-- The ratio cost dominates the ordinary score cost, even at t = 0. -/
lemma Parent.ordinary_le_cost (P : Parent X Y) :
    avg P.μ (fun x => avg (P.p x) (fun y => P.H x y ^ 2)) ≤ P.cost := by
  apply avg_mono P.μ_nonneg
  intro x
  apply avg_mono (P.p_nonneg x)
  intro y
  rcases (P.t_nonneg x y).eq_or_lt with h|h
  · simp [P.support x y h.symm]
  exact (le_div_iff₀ h).mpr (mul_le_of_le_one_right (sq_nonneg _) (P.t_le x y))

lemma corrected_cost [DecidableEq Y] (m K g t : Y → ℝ) (b : Y)
    (hm : ∀ y, 0 ≤ m y) (ht : ∀ y, 0 ≤ t y) (hb : 0 < m b) (hb' : 0 < t b)
    {C D : ℝ} (hK : avg m (fun y => K y ^ 2 / t y) ≤ C * avg m (fun y => g y ^ 2))
    (hD : (avg m g - avg m K) ^ 2 ≤ D * m b * t b * avg m (fun y => g y ^ 2)) :
    avg m (fun y => (K y + correction m K g b y) ^ 2 / t y) ≤
      2 * (C + D) * avg m (fun y => g y ^ 2) := by
  have hbase : avg m (fun y => correction m K g b y ^ 2 / t y) ≤
      D * avg m (fun y => g y ^ 2) := by
    change (∑ y, m y * (correction m K g b y ^ 2 / t y)) ≤ _
    simp only [correction, ite_pow, zero_pow (by decide : 2 ≠ 0), ite_div, zero_div,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    field_simp
    linear_combination hD
  calc
    _ ≤ avg m (fun y => 2 * (K y ^ 2 / t y + correction m K g b y ^ 2 / t y)) := by
      apply avg_mono hm
      intro y
      rw [← add_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (K y - correction m K g b y)]) (ht y)
    _ = 2 * (avg m (fun y => K y ^ 2 / t y) +
        avg m (fun y => correction m K g b y ^ 2 / t y)) := by
      rw [avg_scale]
      simp only [avg, mul_add, sum_add_distrib]
    _ ≤ _ := by linear_combination 2 * hK + 2 * hbase

/-- Normalization by the legal count preserves a homogeneous cost bound. -/
lemma normalize_cost (m H g t : Y → ℝ) {A C : ℝ} (hA : 0 ≤ A)
    (h : avg m (fun y => H y ^ 2 / t y) ≤ C * avg m (fun y => g y ^ 2)) :
    avg (fun y => m y / A) (fun y => H y ^ 2 / t y) ≤
      C * avg (fun y => m y / A) (fun y => g y ^ 2) := by
  have heq (f : Y → ℝ) : avg (fun y => m y / A) f = avg m f / A := by
    simp only [avg, sum_div, div_mul_eq_mul_div]
  rw [heq, heq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hA

end
end Endpoint.Masks
