import ColoringFiveQuarters.Defs

/-!
# Polynomial retention in the two stages of the reveal lemma

Section 9 uses a backward recurrence during the random permutation, then
ordinary pins on accepted histories. The pin count may vary with the history.
-/

namespace Endpoint.Recurrence
open Finset

/-- One step of the polynomial bound, valid even at the first reveal. -/
lemma factor (k C : ℕ) :
    ((k : ℝ) + 1) ^ C * (1 + C / ((k : ℝ) + 1)) ≤
      (((k + 1 : ℕ) : ℝ) + 1) ^ C := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (k + 1 : ℝ) by
    linarith [one_div_pos.mpr hk]) C
  rw [← mul_one_div (C : ℝ)]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hk.le C)).trans ?_
  rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hk.ne', Nat.cast_add, Nat.cast_one]

lemma harmonic_product (T C : ℕ) :
    ∏ k ∈ range T, (1 + C / ((k : ℝ) + 1)) ≤ ((T : ℝ) + 1) ^ C := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (factor k C)

/-- Unrolling (43), keeping the accumulated additive loss inside the factor.
This is (44) with the denominator cleared. -/
lemma backward (V : ℕ → ℝ) (T C : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : ∀ k ≤ T, 0 ≤ V k)
    (hstep : ∀ k < T, V k ≤ (1 + C / ((k : ℝ) + 1)) * V (k+1) + δ) :
    V 0 ≤ ((T : ℝ) + 1) ^ C * (V T + T * δ) := by
  induction T with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun j hj => hV j (by omega)) (fun j hj => hstep j (by omega))
    have hk : 0 ≤ δ + k * δ := by positivity
    have hb : 0 ≤ C / ((k : ℝ) + 1) := by positivity
    calc
      _ ≤ ((k : ℝ) + 1) ^ C * (V k + k * δ) := ih'
      _ ≤ ((k : ℝ) + 1) ^ C *
          ((1 + C / ((k : ℝ) + 1)) * (V (k+1) + ((k+1 : ℕ) : ℝ) * δ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        push_cast
        linear_combination hstep k (by omega) + mul_nonneg hb hk
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (factor k C)
          (add_nonneg (hV _ le_rfl) (by positivity))

/-- A pin retaining at least 1 - 1/(c k) loses at most a factor 1 + D/k
in the backward direction when c k and c D are both at least two. -/
lemma pin_reciprocal {c k D : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hck : 2 ≤ c * k) (hD : 2 ≤ c * D) :
    1 ≤ (1 + D / k) * (1 - 1 / (c * k)) := by
  have hD' : 0 ≤ D := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c * D) hc
  field_simp
  linear_combination (mul_le_mul_of_nonneg_left hck hD') / 2 +
    (mul_le_mul_of_nonneg_left hD hk.le) / 2

/-- Ordinary pins, including the case when the threshold already holds.
At k remaining sites, V k is the expected variance for that stage. -/
lemma pins (V : ℕ → ℝ) (K k₀ D : ℕ) {c : ℝ} (hc : 0 < c)
    (hstart : 2 ≤ c * ((k₀ : ℝ) + 1)) (hD : 2 ≤ c * D)
    (hV : ∀ k ≤ K, 0 ≤ V k)
    (hstep : ∀ k, k₀ ≤ k → k < K →
      (1 - 1 / (c * ((k : ℝ) + 1))) * V (k+1) ≤ V k) :
    V K ≤ ((K : ℝ) + 1) ^ D * V (min K k₀) := by
  induction K with
  | zero => simp
  | succ k ih =>
    by_cases h : k₀ ≤ k
    · have ih' := ih (fun j hj => hV j (by omega))
        (fun j h1 h2 => hstep j h1 (by omega))
      rw [min_eq_right h] at ih'
      rw [min_eq_right (show k₀ ≤ k.succ by omega)]
      have hck : 2 ≤ c * ((k : ℝ) + 1) := by
        refine hstart.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
        exact add_le_add_left (by exact_mod_cast h) _
      have hr := pin_reciprocal (by positivity) hc hck hD
      calc
        V (k+1) ≤ (1 + D / ((k : ℝ) + 1)) * (V k) := by
          have ht := mul_le_mul_of_nonneg_right hr (hV (k+1) le_rfl)
          rw [one_mul, mul_assoc] at ht
          exact ht.trans (mul_le_mul_of_nonneg_left (hstep k h (by omega)) (by positivity))
        _ ≤ (1 + D / ((k : ℝ) + 1)) * (((k : ℝ) + 1) ^ D * V k₀) :=
          mul_le_mul_of_nonneg_left ih' (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc, mul_comm (1 + _)]
          exact mul_le_mul_of_nonneg_right (factor k D) (hV _ (by omega))
    · rw [min_eq_left (by omega : k.succ ≤ k₀)]
      exact le_mul_of_one_le_left (hV _ le_rfl) (one_le_pow₀ (by simp; positivity))

private lemma scale_mono {k n : ℕ} (hk : k ≤ n) (D : ℕ) :
    ((k : ℝ) + 1) ^ D ≤ ((n : ℝ) + 1) ^ D := by
  gcongr

variable {H : Type*} [Fintype H]

/-- The accepted weights need not sum to one. In particular the proof
never divides by the probability of acceptance. -/
lemma accepted_pins (μ : H → ℝ) (K : H → ℕ) (W : H → ℕ → ℝ)
    {n k₀ D : ℕ} {c : ℝ} (hc : 0 < c)
    (hstart : 2 ≤ c * ((k₀ : ℝ) + 1)) (hD : 2 ≤ c * D)
    (hμ : ∀ h, 0 ≤ μ h) (hK : ∀ h, K h ≤ n)
    (hW : ∀ h k, k ≤ K h → 0 ≤ W h k)
    (hpin : ∀ h k, k₀ ≤ k → k < K h →
      (1 - 1 / (c * ((k : ℝ) + 1))) * W h (k+1) ≤ W h k) :
    ∑ h, μ h * W h (K h) ≤
      ((n : ℝ) + 1) ^ D * ∑ h, μ h * W h (min (K h) k₀) := by
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  rw [mul_left_comm _ (μ h)]
  apply mul_le_mul_of_nonneg_left _ (hμ h)
  exact (pins (W h) (K h) k₀ D hc hstart hD (hW h) (hpin h)).trans
    (mul_le_mul_of_nonneg_right (scale_mono (hK h) D) (hW h _ (min_le_left _ _)))

/-- Combine (44) with the rejection loss and the final ordinary pins.
The polynomial exponent absorbs the constant C uniformly in n ≥ 1. -/
lemma combine {n T C D : ℕ} (hn : 1 ≤ n) (hT : T ≤ n)
    {R E V loss : ℝ} (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hproj : loss ≤ C * E)
    (hback : 1 ≤ ((T : ℝ) + 1) ^ C * (V + T * (C * E)))
    (hret : V ≤ ((n : ℝ) + 1) ^ D * R + C * E) :
    loss ≤ ((n : ℝ) + 1) ^ (C + (C + D + 1)) * E ∧
    1 ≤ ((n : ℝ) + 1) ^ (C + (C + D + 1)) * (R + E) := by
  let N := (n : ℝ) + 1
  have hN : 1 ≤ N := by unfold N; simp
  have hC : (C : ℝ) ≤ N ^ C := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ n by linarith [(Nat.cast_nonneg (α := ℝ) n)]) C
    unfold N
    rw [add_comm]
    refine le_trans ?_ h
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) C) hn']
  constructor
  · exact hproj.trans (mul_le_mul_of_nonneg_right
      (hC.trans (pow_le_pow_right₀ hN (by omega))) hE)
  have hcr : N ^ D ≤ N ^ (C + D + 1) := pow_le_pow_right₀ hN (by omega)
  have hce : ((T : ℝ) + 1) * C ≤ N ^ (C + D + 1) := by
    rw [pow_succ, mul_comm (N ^ _)]
    exact mul_le_mul (by unfold N; gcongr) (hC.trans (pow_le_pow_right₀ hN (by omega)))
      (Nat.cast_nonneg _) (by unfold N; positivity)
  have htot : V + T * (C * E) ≤ N ^ (C + D + 1) * (R + E) := by
    rw [mul_add]
    change V ≤ N ^ D * R + C * E at hret
    linear_combination hret + mul_le_mul_of_nonneg_right hcr hR +
      mul_le_mul_of_nonneg_right hce hE
  change 1 ≤ N ^ _ * _
  rw [pow_add, mul_assoc]
  refine hback.trans ((mul_le_mul_of_nonneg_left htot (by positivity)).trans ?_)
  exact mul_le_mul_of_nonneg_right (scale_mono hT C)
    (mul_nonneg (one_le_pow₀ hN |>.trans' zero_le_one) (add_nonneg hR hE))

/-- Equation (2) from (43), the projection and rejection estimates, and the
one-step variance fraction for an ordinary pin. R is the final variance
weighted by the indicator of acceptance. -/
theorem reveal {n T C D k₀ : ℕ} {E loss R c : ℝ}
    (V : ℕ → ℝ) (μ : H → ℝ) (K : H → ℕ) (W : H → ℕ → ℝ)
    (hn : 1 ≤ n) (hT : T ≤ n) (hE : 0 ≤ E)
    (hproj : loss ≤ C * E)
    (hzero : V 0 = 1) (hV : ∀ k ≤ T, 0 ≤ V k)
    (hstep : ∀ k < T, V k ≤ (1 + C / ((k : ℝ) + 1)) * V (k+1) + C * E)
    (hreject : V T ≤ (∑ h, μ h * W h (K h)) + C * E)
    (hc : 0 < c) (hstart : 2 ≤ c * ((k₀ : ℝ) + 1)) (hD : 2 ≤ c * D)
    (hμ : ∀ h, 0 ≤ μ h) (hK : ∀ h, K h ≤ n)
    (hW : ∀ h k, k ≤ K h → 0 ≤ W h k)
    (hpin : ∀ h k, k₀ ≤ k → k < K h →
      (1 - 1 / (c * ((k : ℝ) + 1))) * W h (k+1) ≤ W h k)
    (hfinal : R = ∑ h, μ h * W h (min (K h) k₀)) :
    loss ≤ ((n : ℝ) + 1) ^ (C + (C + D + 1)) * E ∧
    1 ≤ ((n : ℝ) + 1) ^ (C + (C + D + 1)) * (R + E) := by
  subst R
  have hb := backward V T C (mul_nonneg (Nat.cast_nonneg C) hE) hV hstep
  rw [hzero] at hb
  have hp := accepted_pins μ K W hc hstart hD hμ hK hW hpin
  exact combine hn hT hE
    (sum_nonneg fun h _ => mul_nonneg (hμ h) (hW h _ (min_le_left _ _)))
    hproj hb (hreject.trans (add_le_add_left hp _))

end Endpoint.Recurrence
