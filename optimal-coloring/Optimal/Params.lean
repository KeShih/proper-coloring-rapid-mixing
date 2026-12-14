import Optimal.Base

namespace Optimal

open Real

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  convert one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num) using 1
  norm_num

/-- The tangent bound for the logarithm at `4u` controls the lower tail. -/
private lemma small_low {u : ℝ} (hu : 0 < u) (hb : u ≤ 1 / 8) :
    u ^ (1 - 2 * u) ≤ 1 - (1 - 2 * u) := by
  have hv : 0 < 4 * u := by positivity
  have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hv) hv.le
  have h4 : log 4 = 2 * log 2 := by
    convert log_pow (2 : ℝ) 2 using 1 <;> norm_num
  rw [mul_sub, mul_inv_cancel₀ hv.ne', log_mul (by norm_num) hu.ne', h4] at h
  rw [sub_sub_cancel, rpow_le_iff_le_log hu (by positivity), log_mul (by norm_num) hu.ne']
  linarith only [h, mul_nonneg (show 0 ≤ 1 - 4 * u by linarith) (sub_nonneg.mpr half_le_log_two)]

private lemma small_clip {x u : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u ^ 2)
    (hu : 0 < u) (hb : u ≤ 1 / 8) :
    Clip (exp (3 * x)) (u / 2) (1 - 2 * u) u 2 (1 - 2 * u) := by
  have ht : 0 < 1 - 2 * u := by linarith
  have ht1 : 1 - 2 * u < 1 := by linarith
  have hr : (1 - 2 * u) * (1 - 2 * u) ≤ 1 := mul_le_one₀ ht1.le ht.le ht1.le
  refine ⟨one_le_exp_iff.mpr (by positivity), by positivity, by linarith, ht, ht1.le,
    hu, by linarith, by norm_num, ht, ht1, ?_, small_low hu hb, ?_⟩
  · have hM : 1 ≤ 2 / u := (le_div_iff₀ hu).mpr (by linarith)
    calc
      _ ≤ u / 2 * (2 / u) :=
        mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hM hr) (by positivity)
      _ = 1 := by field_simp
  · rw [rpow_def_of_pos (by norm_num), ← exp_add, exp_le_one_iff]
    have hlog := mul_le_mul_of_nonneg_right half_le_log_two (sub_nonneg.mpr hr)
    nlinarith only [hlog, hxu, mul_le_mul_of_nonneg_left hb hu.le, hu]

private lemma large_low {t : ℝ} (ht : 0 < t) (hb : t ≤ 1 / 2) :
    (exp (-2)) ^ t ≤ 1 - t := by
  have hv : 0 < 1 - t := by linarith
  rw [rpow_le_iff_le_log (exp_pos _) hv, log_exp]
  apply le_trans _ (one_sub_inv_le_log_of_pos hv)
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hv]
  nlinarith

private lemma large_clip {κ x : ℝ} (hk : 0 < κ) (hk1 : κ < 1)
    (hx : 0 ≤ x) (hxb : x ≤ 1 / κ - 1) :
    Clip (exp (3 * x)) (1 - κ / 2) (κ / 2) (exp (-2)) (exp (6 / κ)) (κ / 16) := by
  have ha : 0 < 1 - κ / 2 := by linarith
  refine ⟨one_le_exp_iff.mpr (by positivity), ha, by linarith, by positivity,
    by linarith, exp_pos _, exp_le_one_iff.mpr (by norm_num), one_le_exp_iff.mpr (by positivity),
    by positivity, by linarith, ?_, large_low (by positivity) (by linarith), ?_⟩
  · rw [← exp_sub, rpow_def_of_pos (exp_pos _), log_exp]
    have h := log_le_sub_one_of_pos ha
    nth_rw 1 [← exp_log ha]
    rw [← exp_add, exp_le_one_iff]
    have hb : (6 / κ - -2) * (κ / 2 * (κ / 16)) ≤ κ / 4 := by
      field_simp
      linarith
    linarith
  · rw [rpow_def_of_pos (exp_pos _), log_exp, ← exp_add, exp_le_one_iff]
    have hb : 3 * x * κ ≤ 3 := by
      have := (le_div_iff₀ hk).mp (show x + 1 ≤ 1 / κ by linarith)
      nlinarith
    field_simp
    nlinarith

/-- Clipping parameters for a site of normalized degree `x`. A positive upper
bound `z` allows the same statement to cover sites of degree zero. -/
theorem exists_params {κ x z : ℝ} (hk : 0 < κ) (hk1 : κ < 1) (hx : 0 ≤ x)
    (hxb : x ≤ 1 / κ - 1) (hz : 0 < z) (hxz : x ≤ z) :
    ∃ α ρ m M t : ℝ, Clip (exp (3 * x)) α ρ m M t ∧
      ρ ≤ 1 - (x / (1 + x)) / α ∧ κ ^ 2 / 32 ≤ ρ * t ∧ 1 - ρ * t ≤ 8 * sqrt z := by
  have hu : 0 < sqrt z := sqrt_pos.mpr hz
  have hxu : x ≤ (sqrt z) ^ 2 := by rwa [sq_sqrt hz.le]
  by_cases hb : sqrt z ≤ 1 / 8
  · refine ⟨_, _, _, _, _, small_clip hx hxu hu hb, ?_, ?_, ?_⟩
    · apply sub_le_sub_left
      rw [div_le_iff₀ (by positivity : 0 < sqrt z / 2)]
      exact (div_le_self hx (by linarith : 1 ≤ 1 + x)).trans (by nlinarith)
    · nlinarith
    · nlinarith
  · refine ⟨_, _, _, _, _, large_clip hk hk1 hx hxb, ?_, le_of_eq (by ring), ?_⟩
    · have hxk := (le_div_iff₀ hk).mp (show x + 1 ≤ 1 / κ by linarith)
      have h : x / (1 + x) ≤ 1 - κ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < 1 - κ / 2)]
      nlinarith
    · nlinarith

end Optimal
