import Optimal.Base

/-! # A common time bound for entropy decay and Hamming contraction -/

namespace Optimal

private lemma log_ratio_nonneg {n δ : ℝ} (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1 / 2) :
    0 ≤ Real.log (n / δ) :=
  Real.log_nonneg ((one_le_div hd).mpr (by linarith))

/-- For at most `6*n` colors the initial entropy is at most `6*n^2`.
The time bound absorbs this factor and gives squared error at most `δ^2`. -/
theorem time_sq {n C κ δ t z v : ℝ}
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hk : 0 < κ) (hk1 : κ < 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2)
    (hz : 0 < z) (hzb : Real.log z ≤ n * Real.log (6 * n))
    (hv : v ^ 2 ≤ Real.exp (-(κ / (C * n) * t)) * Real.log z)
    (ht : 10 * (C / κ) * n * (1 + Real.log (n / δ)) ≤ t) : v ≤ δ := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hC0 : 0 < C := hk.trans (hk1.trans_le hC)
  refine le_of_sq_le_sq (hv.trans ?_) hd.le
  rcases le_or_gt z 1 with hz1 | hz1
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.log_nonpos hz.le hz1)).trans (sq_nonneg δ)
  have hlog := Real.log_pos hz1
  have hinit : Real.log z ≤ 6 * n ^ 2 := by
    calc
      _ ≤ n * Real.log (6 * n) := hzb
      _ ≤ n * (6 * n) := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (show 0 < 6 * n by positivity)]) hn0.le
      _ = _ := by ring
  have hdecay : 10 * (1 + Real.log (n / δ)) ≤ κ / (C * n) * t := by
    calc
      _ = κ / (C * n) * (10 * (C / κ) * n * (1 + Real.log (n / δ))) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) hlog) (by positivity)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' hlog.ne', Real.log_exp, Real.log_pow]
  have hinit' := Real.log_le_log hlog hinit
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hinit'
  have hratio := log_ratio_nonneg hn hd hd1
  rw [Real.log_div hn0.ne' hd.ne'] at hdecay hratio
  norm_num at hinit' ⊢
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]

/-- The same time bound suffices in the large-palette contraction regime. -/
theorem time_large {n C κ δ t v : ℝ}
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hk : 0 < κ) (hk1 : κ < 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1 / 2)
    (hv : v ≤ n * Real.exp (-t / (3 * n)))
    (ht : 10 * (C / κ) * n * (1 + Real.log (n / δ)) ≤ t) : v ≤ δ := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hratio := log_ratio_nonneg hn hd hd1
  have hfactor : 1 ≤ C / κ := (one_le_div hk).mpr (hk1.le.trans hC)
  have hdecay : Real.log (n / δ) ≤ t / (3 * n) := by
    apply (le_div_iff₀ (by positivity : 0 < 3 * n)).mpr
    calc
      _ ≤ 10 * 1 * n * (1 + Real.log (n / δ)) := by nlinarith
      _ ≤ 10 * (C / κ) * n * (1 + Real.log (n / δ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfactor (by norm_num)) hn0.le) (by positivity)
      _ ≤ _ := ht
  refine hv.trans ((Real.log_le_log_iff (mul_pos hn0 (Real.exp_pos _)) hd).mp ?_)
  rw [Real.log_mul hn0.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div]
  rw [Real.log_div hn0.ne' hd.ne'] at hdecay
  linarith

end Optimal
