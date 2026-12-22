import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Error control for the edge-counting product

A uniform additive error bound for the edge probabilities implies relative
accuracy for the count. The estimates below are deterministic and also cover
the empty product.
-/

namespace SpareOne

open Finset

/-- The relative error of a partial product grows by at most `t` per factor
as long as the total error budget is at most one. -/
private theorem partial_product_accuracy {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (hbudget : m * t ≤ 1)
    (p a : Fin m → ℝ) (hp : ∀ i, 1 / 2 ≤ p i)
    (ha : ∀ i, |a i - p i| ≤ t / 16) (s : Finset (Fin m)) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, p i| ≤ (s.card * t) * ∏ i ∈ s, p i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let A := ∏ j ∈ s, a j
    let P := ∏ j ∈ s, p j
    have hpi : 0 ≤ p i := by linarith [hp i]
    have hP : 0 ≤ P := prod_nonneg fun j _ => by linarith [hp j]
    have hs : (s.card : ℝ) ≤ m := by
      exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin m)
    have hle : s.card * t ≤ (1 : ℝ) := (mul_le_mul_of_nonneg_right hs ht).trans hbudget
    have hA : |A| ≤ 2 * P := by
      calc
        |A| = |A - P + P| := by rw [sub_add_cancel]
        _ ≤ |A - P| + |P| := abs_add_le _ _
        _ ≤ s.card * t * P + P := add_le_add ih (abs_of_nonneg hP).le
        _ ≤ 2 * P := by linarith [mul_le_mul_of_nonneg_right hle hP]
    have hstep : |a i - p i| * |A| ≤ t * (p i * P) := by
      calc
        _ ≤ (t / 16) * (2 * P) := mul_le_mul (ha i) hA (abs_nonneg _) (by positivity)
        _ = t * ((1 / 8) * P) := by ring
        _ ≤ t * (p i * P) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith [hp i]) hP) ht
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    change |a i * A - p i * P| ≤ (s.card + 1) * t * (p i * P)
    calc
      _ = |(a i - p i) * A + p i * (A - P)| := by congr 1; ring
      _ ≤ |(a i - p i) * A| + |p i * (A - P)| := abs_add_le _ _
      _ = |a i - p i| * |A| + p i * |A - P| := by rw [abs_mul, abs_mul, abs_of_nonneg hpi]
      _ ≤ t * (p i * P) + p i * (s.card * t * P) :=
        add_le_add hstep (mul_le_mul_of_nonneg_left ih hpi)
      _ = _ := by ring

/-- Each factor is at least one half. Absolute accuracy ε/(16m) in each
estimated factor suffices for relative accuracy ε of the product. -/
theorem product_accuracy {m : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (p a : Fin m → ℝ) (hp : ∀ i, 1 / 2 ≤ p i)
    (ha : ∀ i, |a i - p i| ≤ ε / (16 * m)) :
    |(∏ i, a i) - ∏ i, p i| ≤ ε * ∏ i, p i := by
  by_cases hm : m = 0
  · subst m
    simpa using hε.le
  have hpos : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have heq : (m : ℝ) * (ε / m) = ε := mul_div_cancel₀ _ hpos
  have hb : (m : ℝ) * (ε / m) ≤ 1 := heq.le.trans hε'.le
  have ha' (i : Fin m) : |a i - p i| ≤ ε / m / 16 := by
    rw [div_div, mul_comm]
    exact ha i
  have h := partial_product_accuracy (by positivity) hb p a hp ha' univ
  simpa only [card_univ, Fintype.card_fin, heq] using h

/-- Successive count ratios telescope, including when no edges are added. -/
theorem product_ratios (m : ℕ) (Z : ℕ → ℝ) (hZ : ∀ j < m, 0 < Z j) :
    Z 0 * (∏ i : Fin m, Z (i.val + 1) / Z i.val) = Z m := by
  rw [Fin.prod_univ_eq_prod_range (fun j => Z (j + 1) / Z j) m]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc, ih (fun j hj => hZ j (Nat.lt_succ_of_lt hj))]
    exact mul_div_cancel₀ _ (hZ m (Nat.lt_succ_self m)).ne'

/-- Convert the simultaneous estimates of the edge probabilities to an
estimate of the final count with its initial normalization restored. -/
theorem count_accuracy {m : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (Z : ℕ → ℝ) (hZ : ∀ j ≤ m, 0 < Z j) (p a : Fin m → ℝ)
    (hr : ∀ i, p i = Z (i.val + 1) / Z i.val) (hp : ∀ i, 1 / 2 ≤ p i)
    (ha : ∀ i, |a i - p i| ≤ ε / (16 * m)) :
    |Z 0 * (∏ i, a i) - Z m| ≤ ε * Z m := by
  have htel : Z 0 * (∏ i, p i) = Z m := by
    rw [show p = fun i => Z (i.val + 1) / Z i.val from funext hr]
    exact product_ratios m Z (fun j hj => hZ j hj.le)
  rw [← htel, ← mul_sub, abs_mul, abs_of_pos (hZ 0 (Nat.zero_le _)), mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (product_accuracy hε hε' p a hp ha) (hZ 0 (Nat.zero_le _)).le

end SpareOne
