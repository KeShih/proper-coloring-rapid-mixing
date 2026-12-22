import ColoringFiveQuarters.Defs
import Mathlib.Data.Fintype.CardEmbedding

/-! # Counting ordered schedules without replacement -/

namespace Endpoint.Order

open Finset

noncomputable section

variable (S : Type*) [Fintype S] {t : ℕ}

/-- One ordered tuple in a uniform sample without replacement. -/
def tupleWeight (t : ℕ) : ℝ := 1 / (Fintype.card (Fin t ↪ S) : ℝ)

lemma tuple_nonneg (t : ℕ) : 0 ≤ tupleWeight S t := by unfold tupleWeight; positivity

lemma tuple_total (ht : t ≤ Fintype.card S) :
    ∑ _ : Fin t ↪ S, tupleWeight S t = 1 := by
  have h : 0 < Fintype.card (Fin t ↪ S) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr ht
  rw [sum_const, card_univ, nsmul_eq_mul, tupleWeight,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.ne')]

lemma tuple_ratio (ht : t < Fintype.card S) :
    tupleWeight S t = ((Fintype.card S : ℝ) - t) * tupleWeight S (t + 1) := by
  have h : (t : ℝ) < Fintype.card S := by exact_mod_cast ht
  unfold tupleWeight
  simp only [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_succ,
    Nat.cast_mul, Nat.cast_sub ht.le]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr h.ne')]

end

end Endpoint.Order
