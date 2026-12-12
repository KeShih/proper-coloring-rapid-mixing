import Endpoint.Thinning

/-! # Comparing a restricted pair weight with the full mask weight -/

open Finset
namespace Endpoint.Thinning

variable {V : Type*} [DecidableEq V] (s Q P N : Finset V)

private lemma sample_scale {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    sample s ρ Q P N 1 (ρ / (7/8) * t) =
      ((7/8) / ρ) ^ (Q.filter fun v => v ∈ P).card * sample s (7/8) Q P N 1 t := by
  have h : ((7/8) / ρ) ^ (Q.filter fun v => v ∈ P).card =
      ∏ v ∈ Q, if v ∈ P then (7/8) / ρ else 1 := by
    rw [← prod_filter, prod_const]
  unfold sample
  rw [h, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro v _
  have he : ρ / (7/8) * t / ρ = t / (7/8) := by field_simp
  rw [he]
  split_ifs <;> ring

private lemma continuous_pair_kernel (r : ℝ) :
    Continuous (fun p => 2 * (1-p) * sample s r Q P N 1 p) := by
  refine Continuous.mul (f := fun p : ℝ => 2 * (1-p)) (g := sample s r Q P N 1)
    (by fun_prop) ?_
  unfold sample
  refine Continuous.mul (continuous_finsetProd
    (f := fun v p => if v ∈ P then 1 / r else if v ∈ N then p / r else 1 - p / r)
    Q ?_) continuous_const
  intro v _
  by_cases hv : v ∈ P
  · simp only [hv, if_true]; fun_prop
  by_cases hn : v ∈ N <;> simp only [hv, hn, if_false, if_true] <;> fun_prop

/-- Rescaling the integration variable preserves the negative-test probabilities.
Only the two positive prescriptions can enlarge the slot product. -/
theorem pair_restricted_le_full {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 7/8) (hP : P.card = 2) :
    pair s ρ Q P N (ρ/2) ≤ (2 / ρ^2) * pair s (7/8) Q P N (1/2) := by
  let k := ρ / (7/8)
  let f := fun t : ℝ => 2 * (1-t) * sample s ρ Q P N 1 t
  let g := fun t : ℝ => 2 * (1-t) * sample s (7/8) Q P N 1 t
  have hf : Continuous f := continuous_pair_kernel s Q P N ρ
  have hg : Continuous g := continuous_pair_kernel s Q P N (7/8)
  have hk' : k ≤ 1 := (div_le_one (by norm_num : (0:ℝ) < 7/8)).mpr hρ'
  have hcard : (Q.filter fun v => v ∈ P).card ≤ 2 :=
    (card_le_card (show (Q.filter fun v => v ∈ P) ⊆ P from
      fun v hv => (mem_filter.mp hv).2)).trans_eq hP
  have hpow : ((7/8) / ρ) ^ (Q.filter fun v => v ∈ P).card ≤ 1 / ρ^2 := by
    calc
      _ ≤ ((7/8) / ρ) ^ 2 := pow_le_pow_right₀ ((one_le_div hρ).mpr hρ') hcard
      _ ≤ (1 / ρ) ^ 2 := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by norm_num) hρ.le) _
      _ = _ := by rw [div_pow, one_pow]
  calc
    _ = ∫ t : ℝ in 0..7/16, k * f (k * t) := by
      rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_left, mul_zero,
        show k * (7/16) = ρ / 2 by unfold k; ring]
      rfl
    _ ≤ (2 / ρ^2) * (∫ t : ℝ in 0..7/16, g t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul (hf.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        ((continuous_const.mul hg).intervalIntegrable _ _)
      intro t ht
      have ht₀ := ht.1
      have ht₁ := ht.2
      have hfac : k * (2 * (1-k*t)) ≤ 2 * (2 * (1-t)) := by
        nlinarith [mul_nonneg (sq_nonneg k) ht₀]
      have hpos := sample_nonneg s (7/8) (by norm_num) Q P N (a := 1) zero_le_one ht₀
        (by linarith)
      change k * f (k*t) ≤ (2 / ρ^2) * g t
      unfold f g k
      rw [sample_scale s Q P N hρ]
      calc
        _ = (k * (2 * (1-k*t)) * ((7/8) / ρ) ^ (Q.filter fun v => v ∈ P).card) *
            sample s (7/8) Q P N 1 t := by unfold k; ring
        _ ≤ (2 * (2 * (1-t)) * (1 / ρ^2)) * sample s (7/8) Q P N 1 t :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfac hpow (by positivity) (by linarith)) hpos
        _ = _ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
        _ (hg.intervalIntegrable _ _)
      filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioc (α := ℝ))] with t ht
      have ht₁ := ht.2
      exact mul_nonneg (by linarith : 0 ≤ 2 * (1-t))
        (sample_nonneg s (7/8) (by norm_num) Q P N zero_le_one ht.1.le (by linarith))

end Endpoint.Thinning
