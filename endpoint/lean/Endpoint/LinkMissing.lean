import Endpoint.LinkDonors

/-! # Weighted missing edges on the conditional island board

The expectation is the uniform expectation on actual proper list colorings.
The proof uses the endpoint count and the injection for two-row exchanges.
No column restrictions or upper bounds on color class sizes are needed.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Link

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

noncomputable section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- Count the total mass of all exchanges by their new available color. -/
theorem exchanges_total {m : (V → C) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hm : ∀ x ∈ Ω G L, 0 ≤ m x)
    (htilt : ∀ a ∈ Ω G L, ∀ b ∈ Ω G L, (univ.filter fun i => a i ≠ b i).card ≤ 2 →
      m a ≤ R * m b) :
    ∑ x ∈ Ω G L, ((∑ v, ∑ z, (endpoints G L x v z).card : ℕ) : ℝ) * m x ≤
      (Fintype.card V : ℝ) * (R * ∑ x ∈ Ω G L, (totalPalette G L x : ℝ) * m x) := by
  have atRow (v : V) :
      ∑ x ∈ Ω G L, ((∑ z, (endpoints G L x v z).card : ℕ) : ℝ) * m x ≤
        (Fintype.card V : ℝ) * (R * ∑ x ∈ Ω G L, (availCard G L x v : ℝ) * m x) := by
    simp only [Nat.cast_sum, sum_mul]
    rw [sum_comm]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun z _ => exchange_sum G L v z hR hm htilt)
  have hs := sum_le_sum (s := univ) fun v _ => atRow v
  rw [← mul_sum, ← mul_sum] at hs
  simp only [totalPalette, Nat.cast_sum, sum_mul] at hs ⊢
  rw [sum_comm] at hs
  refine hs.trans_eq ?_
  congr 2
  exact sum_comm

variable [Nonempty V]

/-- Weighted missing-edge estimate in sums, with an explicit constant. -/
theorem weighted_missing_sum
    (P : Finset C) (hrow : ∀ v, 8 * (P \ L v).card ≤ Fintype.card V)
    (hPL : ∀ v, L v ⊆ P)
    (hdense : ∀ v, 3 * Fintype.card V ≤ 4 * G.degree v)
    (hL : ∀ v, G.degree v ≤ (L v).card)
    {m : (V → C) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hm : ∀ x ∈ Ω G L, 0 ≤ m x)
    (htilt : ∀ a ∈ Ω G L, ∀ b ∈ Ω G L, (univ.filter fun i => a i ≠ b i).card ≤ 2 →
      m a ≤ R * m b) :
    (orderedMissing G : ℝ) * ∑ x ∈ Ω G L, m x ≤
      (40 + 4 * R) * ∑ x ∈ Ω G L, (totalPalette G L x : ℝ) * m x := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ∑ x ∈ Ω G L, (orderedMissing G : ℝ) * n * m x ≤
      ∑ x ∈ Ω G L, (4 * ((∑ v, ∑ z, (endpoints G L x v z).card : ℕ) : ℝ) +
        40 * n * (totalPalette G L x : ℝ)) * m x := by
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (hm x hx)
    unfold n
    exact_mod_cast missing_count G L P hrow hPL hdense hL x hx
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at hs
  have hc := exchanges_total G L hR hm htilt
  apply le_of_mul_le_mul_left _ hn
  unfold n at *
  linarith only [hs, hc]

/-- The normalized estimate for the initial-law palette proof. The
normalization is valid even on an empty set of proper colorings. -/
theorem weighted_missing
    (P : Finset C) (hrow : ∀ v, 8 * (P \ L v).card ≤ Fintype.card V)
    (hPL : ∀ v, L v ⊆ P)
    (hdense : ∀ v, 3 * Fintype.card V ≤ 4 * G.degree v)
    (hL : ∀ v, G.degree v ≤ (L v).card)
    {m : (V → C) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hm : ∀ x ∈ Ω G L, 0 ≤ m x)
    (htilt : ∀ a ∈ Ω G L, ∀ b ∈ Ω G L, (univ.filter fun i => a i ≠ b i).card ≤ 2 →
      m a ≤ R * m b) :
    finE (Ω G L) (fun x => m x * ((orderedMissing G : ℝ) / P.card)) ≤
      (40 + 4 * R) * finE (Ω G L) (fun x => m x * ((totalPalette G L x : ℝ) / P.card)) := by
  have hs := weighted_missing_sum G L P hrow hPL hdense hL hR hm htilt
  unfold finE
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [← mul_div_assoc, ← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← sum_mul, mul_comm]
  simpa only [mul_comm (m _) _] using hs

end

end Endpoint.Link
