import SpareOne.Product

/-! # Relative accuracy of products and inverse products

The blank-pin telescope writes a partition function as `c / ∏ P i`, where
each of the `r` factors satisfies `P i ≥ p₀ > 0`. Absolute accuracy
`ε p₀ / (2r)` in each estimated factor gives relative accuracy `ε` for the
product and for the inverse product (`0 ≤ ε ≤ 1`). This generalizes
`SpareOne.product_accuracy` (factors at least `1/2`, tolerance `ε/(16m)`),
which is recovered as `product_accuracy_half`.

The estimator `invProd` returns the fixed positive value one when some
estimated factor vanishes (COUNT.md §4). Under the accuracy hypothesis every
estimated factor is positive, so the fallback never occurs there.
-/

open Finset

namespace Potts

noncomputable section

open scoped Classical in
/-- `c / ∏ a`, or the fallback value one when some estimated factor is zero. -/
def invProd {r : ℕ} (c : ℝ) (a : Fin r → ℝ) : ℝ :=
  if ∃ i, a i = 0 then 1 else c / ∏ i, a i

/-- Ratios within `η ≤ 1` of one have product in `[1 - rη, 1/(1 - rη)]`
(the upper bound is stated without division). -/
theorem prod_ratio_bounds {r : ℕ} {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (x : Fin r → ℝ)
    (hx : ∀ i, |x i - 1| ≤ η) :
    1 - r * η ≤ ∏ i, x i ∧ (∏ i, x i) * (1 - r * η) ≤ 1 := by
  have hlo : ∀ i, 1 - η ≤ x i := fun i => by linarith [(abs_le.mp (hx i)).1]
  have hhi : ∀ i, x i ≤ 1 + η := fun i => by linarith [(abs_le.mp (hx i)).2]
  have h0 : 0 ≤ 1 - η := by linarith
  have hx0 : ∀ i, 0 ≤ x i := fun i => h0.trans (hlo i)
  have hlow : (1 - η) ^ r ≤ ∏ i, x i := by
    calc (1 - η) ^ r = ∏ _i : Fin r, (1 - η) := by simp
      _ ≤ ∏ i, x i := prod_le_prod (fun _ _ => h0) (fun i _ => hlo i)
  have hupp : ∏ i, x i ≤ (1 + η) ^ r := by
    calc ∏ i, x i ≤ ∏ _i : Fin r, (1 + η) :=
          prod_le_prod (fun i _ => hx0 i) (fun i _ => hhi i)
      _ = (1 + η) ^ r := by simp
  have hbern : 1 - r * η ≤ (1 - η) ^ r := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η by linarith) r
    simpa [sub_eq_add_neg, mul_neg] using this
  refine ⟨hbern.trans hlow, ?_⟩
  have hP0 : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => hx0 i
  calc (∏ i, x i) * (1 - r * η) ≤ (∏ i, x i) * (1 - η) ^ r :=
        mul_le_mul_of_nonneg_left hbern hP0
    _ ≤ (1 + η) ^ r * (1 - η) ^ r := mul_le_mul_of_nonneg_right hupp (pow_nonneg h0 _)
    _ = (1 - η ^ 2) ^ r := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- The ratio form: `|a i - P i| ≤ ε p₀/(2r)` puts `∏ (a i / P i)` in
`[1 - ε/2, 1/(1 - ε/2)]`. -/
private theorem ratio_prod_bounds {r : ℕ} (hr : 0 < r) {p₀ ε : ℝ} (hp : 0 < p₀) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (P a : Fin r → ℝ) (hP : ∀ i, p₀ ≤ P i)
    (ha : ∀ i, |a i - P i| ≤ ε * p₀ / (2 * r)) :
    1 - ε / 2 ≤ ∏ i, (a i / P i) ∧ (∏ i, (a i / P i)) * (1 - ε / 2) ≤ 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hPpos : ∀ i, 0 < P i := fun i => hp.trans_le (hP i)
  have hη0 : 0 ≤ ε / (2 * r) := by positivity
  have hx : ∀ i, |a i / P i - 1| ≤ ε / (2 * r) := by
    intro i
    rw [div_sub_one (hPpos i).ne', abs_div, abs_of_pos (hPpos i), div_le_iff₀ (hPpos i)]
    calc |a i - P i| ≤ ε * p₀ / (2 * r) := ha i
      _ = ε / (2 * r) * p₀ := by ring
      _ ≤ ε / (2 * r) * P i := mul_le_mul_of_nonneg_left (hP i) hη0
  have hη1 : ε / (2 * r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hrη : (r : ℝ) * (ε / (2 * r)) = ε / 2 := by field_simp
  have h := prod_ratio_bounds hη0 hη1 _ hx
  rw [hrη] at h
  exact h

private theorem prod_eq_mul_ratio {r : ℕ} (P a : Fin r → ℝ) (hP : ∀ i, 0 < P i) :
    ∏ i, a i = (∏ i, P i) * ∏ i, (a i / P i) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by field_simp [(hP i).ne']

/-- Relative accuracy of a product from absolute accuracy of its factors. -/
theorem prod_rel_accuracy {r : ℕ} {p₀ ε : ℝ} (hp : 0 < p₀) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (P a : Fin r → ℝ) (hP : ∀ i, p₀ ≤ P i) (ha : ∀ i, |a i - P i| ≤ ε * p₀ / (2 * r)) :
    |∏ i, a i - ∏ i, P i| ≤ ε * ∏ i, P i := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using hε
  have hPpos : ∀ i, 0 < P i := fun i => hp.trans_le (hP i)
  have hPP : 0 < ∏ i, P i := prod_pos fun i _ => hPpos i
  obtain ⟨h1, h2⟩ := ratio_prod_bounds hr hp hε hε1 P a hP ha
  set X := ∏ i, (a i / P i)
  rw [prod_eq_mul_ratio P a hPpos, ← mul_sub_one, abs_mul, abs_of_pos hPP, mul_comm ε]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, ?_⟩) hPP.le
  nlinarith

/-- Relative accuracy of the inverse product; no fallback occurs. -/
theorem invProd_accuracy {r : ℕ} {p₀ ε c : ℝ} (hp : 0 < p₀) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) (P a : Fin r → ℝ) (hP : ∀ i, p₀ ≤ P i)
    (ha : ∀ i, |a i - P i| ≤ ε * p₀ / (2 * r)) :
    (∀ i, 0 < a i) ∧ |invProd c a - c / ∏ i, P i| ≤ ε * (c / ∏ i, P i) := by
  have hPpos : ∀ i, 0 < P i := fun i => hp.trans_le (hP i)
  have hapos : ∀ i, 0 < a i := by
    intro i
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
    have h1 : ε * p₀ / (2 * r) ≤ p₀ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right (hε1.trans hr) hp.le]
    linarith [(abs_le.mp (ha i)).1, hP i]
  refine ⟨hapos, ?_⟩
  have hinv : invProd c a = c / ∏ i, a i := by
    unfold invProd
    rw [if_neg]
    rintro ⟨i, hi⟩
    exact (hapos i).ne' hi
  rw [hinv]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [univ_eq_empty, prod_empty, div_one, sub_self, abs_zero]
    exact mul_nonneg hε hc
  have hPP : 0 < ∏ i, P i := prod_pos fun i _ => hPpos i
  obtain ⟨h1, h2⟩ := ratio_prod_bounds hr hp hε hε1 P a hP ha
  set X := ∏ i, (a i / P i)
  have hX : 0 < X := by linarith
  have hcP : 0 ≤ c / ∏ i, P i := div_nonneg hc hPP.le
  rw [prod_eq_mul_ratio P a hPpos, ← div_div,
    show c / (∏ i, P i) / X - c / ∏ i, P i = c / (∏ i, P i) * (1 / X - 1) by
      field_simp,
    abs_mul, abs_of_nonneg hcP, mul_comm ε]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hcP
  · rw [le_sub_iff_add_le, le_div_iff₀ hX]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hX]
    nlinarith

/-- `SpareOne.product_accuracy` is the case `p₀ = 1/2` (with a weaker tolerance). -/
theorem product_accuracy_half {m : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (p a : Fin m → ℝ) (hp : ∀ i, 1 / 2 ≤ p i)
    (ha : ∀ i, |a i - p i| ≤ ε / (16 * m)) :
    |(∏ i, a i) - ∏ i, p i| ≤ ε * ∏ i, p i := by
  refine prod_rel_accuracy (p₀ := 1 / 2) (by norm_num) hε.le hε'.le p a hp fun i => ?_
  refine (ha i).trans ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (Fin.elim0 i)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end

end Potts
