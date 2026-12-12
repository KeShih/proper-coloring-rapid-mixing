import Endpoint.ThinningMomentPairDefs

/-! # A lower bound for the untruncated pair integral -/

namespace Endpoint.Thinning

/-- In the first part of the integration interval the probability that
none of at most `h` holders is tested is at least one half. -/
theorem pairIntegral_lower {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {j h : ℕ} (hj : j ≤ h) (hh : 0 < h) :
    1 / (4 * r * (h : ℝ)) ≤ pairIntegral r j := by
  let f := fun p : ℝ => 2 * (1-p) * ((1/r)^2 * (1-p/r)^(j-2))
  let b := r / (2 * (h : ℝ))
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ r / 2 := by
    unfold b
    exact div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith)
  have hf : Continuous f := by unfold f; fun_prop
  have ht : 0 ≤ ∫ p : ℝ in b..r/2, f p := by
    apply intervalIntegral.integral_nonneg hb'
    intro p hp
    have h1 : 0 ≤ 1 - p / r := sub_nonneg.mpr ((div_le_one hr).mpr (by linarith [hp.2]))
    have h2 : 0 ≤ 1 - p := by linarith [hp.2]
    unfold f
    positivity
  have hpt (p : ℝ) (hp : p ∈ Set.Icc 0 b) : (1/r)^2 * (1/2) ≤ f p := by
    have h1 : 1 ≤ 2 * (1 - p) := by linarith [hp.2]
    have h2 : p / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith [hp.2])
    have h3 : 0 ≤ p / r := div_nonneg hp.1 hr.le
    have h4 : (h : ℝ) * (p / r) ≤ 1 / 2 := by
      have hp' := (le_div_iff₀ (by positivity : 0 < 2 * (h : ℝ))).mp hp.2
      rw [← mul_div_assoc, div_le_iff₀ hr]
      linarith
    have h5 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(p / r) by linarith) (j - 2)
    rw [← sub_eq_add_neg] at h5
    have h6 : 1 / 2 ≤ (1 - p / r) ^ (j-2) := by
      have hle : ((j-2 : ℕ) : ℝ) ≤ h := by exact_mod_cast (show j-2 ≤ h by omega)
      linarith [mul_le_mul_of_nonneg_right hle h3]
    unfold f
    exact (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)).trans
      (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (by linarith)) h1)
  change _ ≤ ∫ p : ℝ in 0..r/2, f p
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  refine le_trans ?_ (le_add_of_nonneg_right ht)
  calc
    _ = ∫ _p : ℝ in 0..b, (1/r)^2 * (1/2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      unfold b
      field_simp
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hb.le
      (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) hpt

/-- Omitting one holder costs at most two units of duplicate count. -/
theorem expected_pairs_lower {r δ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ)
    {d h : ℕ} (hd : d ≤ h) :
    r / 8 * (((h - 1 : ℕ) : ℝ) - 2 * ((h : ℝ) - d)) ≤
      (δ ^ 2 * (d.choose 2 : ℝ)) * (1 / (4 * r * (h : ℝ))) := by
  rcases Nat.eq_zero_or_pos h with h0 | hh
  · have : d = 0 := by omega
    simp [h0,this]
  have hd' : (d : ℝ) ≤ h := by exact_mod_cast hd
  have h1 : 0 < (h : ℝ) := by exact_mod_cast hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrδ 2)
      (Nat.cast_nonneg (d.choose 2))) (by positivity))
  rw [Nat.cast_choose_two, Nat.cast_sub hh, Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg ((h : ℝ)-d)]

end Endpoint.Thinning
