import Endpoint.ScoreExceptional

/-! # Error control over varying parent spaces -/

open Finset
noncomputable section

namespace Endpoint.Masks

variable {W Z Y : Type*} [Fintype W] [Fintype Z] [Fintype Y]
  {X : W → Type*} [∀ w, Fintype (X w)]

lemma split_absorb {U S B D : ℝ} (hu : 0 ≤ U) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hc : 2 * S + U ≤ B) (hs : S ^ 2 ≤ D * U) :
    U ≤ 2 * B + 4 * D := by
  rcases hu.eq_or_lt with h|h
  · rw [← h]; positivity
  apply (mul_le_mul_iff_of_pos_right h).mp
  linear_combination 2 * mul_le_mul_of_nonneg_right hc h.le + 4 * hs +
    sq_nonneg (U + 2 * S)

/-- The set of legal assignments depends on the selected parent. Both auxiliary
covariances are controlled after averaging in that same parent law. -/
theorem averaged_error (ν : W → ℝ) (hν : ∀ w, 0 ≤ ν w) (P : ∀ w, Parent (X w) Y)
    (L : ∀ w, (P w).Lift Z) (b : ∀ w, Parent.Cutoff (L w))
    (J : W → ℝ) (hJ : ∀ w, 0 ≤ J w)
    {K B D : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hbad : avg ν (fun w => avg (P w).μ (L w).badCost) ≤ B)
    (hscalar : ∀ w, (P w).scalarCost ≤ K * (J w + (b w).U))
    (hpair : (avg ν J / 2) ^ 2 ≤ D * avg ν J)
    (hcov : avg ν (fun w => (b w).covariance) ^ 2 ≤ D * avg ν (fun w => (b w).U)) :
    avg ν (fun w => (P w).error) ≤ K * (2 * B + 8 * D) + B := by
  have huv : 2 * avg ν (fun w => (b w).covariance) + avg ν (fun w => (b w).U) ≤ B := by
    refine le_trans ?_ hbad
    unfold avg
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun w _ => by
      rw [mul_left_comm 2, ← mul_add]
      exact mul_le_mul_of_nonneg_left (b w).compare (hν w)
  have hu := split_absorb (sum_nonneg fun w _ => mul_nonneg (hν w) (b w).U_nonneg)
    hd hb huv hcov
  change avg ν (fun w => (b w).U) ≤ 2 * B + 4 * D at hu
  have hj : avg ν J ≤ 4 * D := by
    have hn : 0 ≤ avg ν J := sum_nonneg fun w _ => mul_nonneg (hν w) (hJ w)
    rcases hn.eq_or_lt with h|h
    · rw [← h]; positivity
    apply (mul_le_mul_iff_of_pos_right h).mp
    linear_combination 4 * hpair
  calc
    _ ≤ K * (avg ν J + avg ν (fun w => (b w).U)) +
          avg ν (fun w => avg (P w).μ (L w).badCost) := by
      unfold avg
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      rw [← mul_add, mul_left_comm K, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((L w).error_le.trans
        (add_le_add_left (hscalar w) _)) (hν w)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hu,hj]) hk) hbad

lemma order_square {B m j V E K L Q G Z : ℝ}
    (hB : 0 ≤ B) (hm : B ≤ m) (hj : 0 < j) (hV : 0 ≤ V)
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hL : L ≤ K * G) (hQ : Q ≤ K * G)
    (h : |Z| ≤ √(B * V / (2 * j) * L) + √(4 * B * (2 * E) * Q)) :
    Z ^ 2 ≤ 16 * K * m * (V / j + E) * G := by
  let a := B * V / (2 * j) * (K * G)
  let b := 4 * B * (2 * E) * (K * G)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have h' : |Z| ≤ √a + √b := h.trans (add_le_add
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL (by positivity)))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ (by positivity))))
  calc
    Z ^ 2 ≤ (√a + √b) ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg Z) h' 2
    _ ≤ 2 * a + 2 * b := by
      nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - √b)]
    _ = K * B * (V / j + 16 * E) * G := by unfold a b; field_simp; ring
    _ ≤ K * m * (16 * (V / j + E)) * G := by
      apply mul_le_mul_of_nonneg_right _ hG
      apply mul_le_mul (mul_le_mul_of_nonneg_left hm hK) _ (by positivity)
        (mul_nonneg hK (hB.trans hm))
      linarith [show 0 ≤ V / j by positivity]
    _ = _ := by ring

end Endpoint.Masks
end
