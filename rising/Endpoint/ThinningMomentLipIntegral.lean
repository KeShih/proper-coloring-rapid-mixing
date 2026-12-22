import Endpoint.ThinningMomentPairDefs

/-! # Uniform integral estimates for the restricted pair law -/

namespace Endpoint.Thinning

private lemma integral_power (k : ℕ) :
    (∫ p : ℝ in 0..1, (1-p)^k) = 1 / ((k : ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) 1, integral_pow]
  simp

private lemma integral_first (k : ℕ) :
    (∫ p : ℝ in 0..1, p * (1-p)^k) = 1 / (((k : ℝ)+1)*(k+2)) := by
  have h : (fun p : ℝ => p * (1-p)^k) = fun p : ℝ => (1-p)^k - (1-p)^(k+1) := by
    funext p
    rw [pow_succ]
    ring
  rw [h, intervalIntegral.integral_sub, integral_power, integral_power]
  · push_cast
    field_simp
    ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

variable {r : ℝ}

private lemma compare_integrals (hr : 0 < r) (hr' : r ≤ 1) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g p)
    (h : ∀ p ∈ Set.Icc (0 : ℝ) (r/2), f p ≤ g p) :
    (∫ p in (0 : ℝ)..r/2, f p) ≤ ∫ p in (0 : ℝ)..1, g p := by
  have h₀ : 0 ≤ r/2 := by positivity
  refine (intervalIntegral.integral_mono_on h₀ (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) h).trans ?_
  apply intervalIntegral.integral_mono_interval le_rfl h₀ (by linarith)
    _ (hg.intervalIntegrable _ _)
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioc (α := ℝ))] with p hp'
  exact hp p ⟨hp'.1.le, hp'.2⟩

private lemma pair_integrand (hr : 0 < r) (hr' : r ≤ 1) (k : ℕ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 (r/2)) :
    0 ≤ 2 * (1-p) * ((1/r)^2 * (1-p/r)^k) ∧
    2 * (1-p) * ((1/r)^2 * (1-p/r)^k) ≤ 2 / r^2 * (1-p)^k := by
  have h₀ : 0 ≤ p := hp.1
  have h₁ : 0 ≤ 1-p := by linarith [hp.2]
  have h₂ : 0 ≤ 1-p/r := sub_nonneg.mpr ((div_le_one hr).mpr (by linarith [hp.2]))
  have h₃ : p ≤ p/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right h₀ hr')
  have h₄ := pow_le_pow_left₀ h₂ (show 1-p/r ≤ 1-p by linarith) k
  refine ⟨by positivity, ?_⟩
  calc
    _ = 2 / r^2 * ((1-p) * (1-p/r)^k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by positivity) (by linarith : 1-p ≤ 1)).trans h₄)
      (by positivity)

theorem pairIntegral_nonneg (hr : 0 < r) (hr' : r ≤ 1) (j : ℕ) :
    0 ≤ pairIntegral r j := by
  apply intervalIntegral.integral_nonneg (by positivity)
  exact fun _ hp => (pair_integrand hr hr' (j-2) hp).1

theorem pairIntegral_upper (hr : 0 < r) (hr' : r ≤ 1) (j : ℕ) :
    pairIntegral r j ≤ 2 / r^2 * (1 / (((j - 2 : ℕ) : ℝ)+1)) := by
  unfold pairIntegral
  rw [← integral_power, ← intervalIntegral.integral_const_mul]
  refine compare_integrals hr hr' (by fun_prop) (by fun_prop) ?_ ?_
  · intro p hp
    have h := sub_nonneg.mpr hp.2
    positivity
  exact fun _ hp => (pair_integrand hr hr' (j-2) hp).2

/-- A further holder contributes one factor of `1-p/r` to the integrand
once a pair is possible. Its decrement therefore uses the first moment. -/
theorem pairIntegral_drop (hr : 0 < r) (hr' : r ≤ 1) (j : ℕ) :
    0 ≤ pairIntegral r j - pairIntegral r (j+1) ∧
    pairIntegral r j - pairIntegral r (j+1) ≤
      2 / r^3 * (1 / ((((j-2:ℕ):ℝ)+1)*(((j-2:ℕ):ℝ)+2))) := by
  by_cases h : j < 2
  · have he : pairIntegral r j = pairIntegral r (j+1) := by
      unfold pairIntegral
      rw [show j+1-2 = j-2 by omega]
    rw [he,sub_self]
    exact ⟨le_rfl, by positivity⟩
  let k := j-2
  let f (p : ℝ) := 2 * (1-p) * ((1/r)^2 * (1-p/r)^k)
  have hf : Continuous f := by unfold f; fun_prop
  have he : pairIntegral r j - pairIntegral r (j+1) =
      ∫ p in (0 : ℝ)..r/2, p / r * f p := by
    unfold pairIntegral
    rw [show j+1-2 = k+1 by unfold k; omega, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro p _
      unfold f k
      rw [pow_succ]
      ring
    all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [he]
  constructor
  · apply intervalIntegral.integral_nonneg (by positivity)
    exact fun _ hp => mul_nonneg (div_nonneg hp.1 hr.le) (pair_integrand hr hr' k hp).1
  · rw [← integral_first, ← intervalIntegral.integral_const_mul]
    refine compare_integrals hr hr' (by fun_prop) (by fun_prop) ?_ ?_
    · intro p hp
      have h₀ := hp.1
      have h₁ := sub_nonneg.mpr hp.2
      positivity
    intro p hp
    refine (mul_le_mul_of_nonneg_left (pair_integrand hr hr' k hp).2
      (div_nonneg hp.1 hr.le)).trans_eq ?_
    unfold k
    ring

end Endpoint.Thinning
