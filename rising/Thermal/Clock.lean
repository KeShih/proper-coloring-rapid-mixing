import Thermal.Evolution
/-! A single uniform threshold for coverage and subsequent contraction. -/
open Real
noncomputable section
namespace Thermal
variable {n δ A R : ℝ}

def threshold (A R : ℝ) := 4 + (4+2*R)*A

lemma log_lower (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1/2) :
    1/2 ≤ Real.log (n / δ) := by
  refine le_trans ?_ (Real.log_le_log (by positivity : 0 < 1 / δ)
    (div_le_div_of_nonneg_right hn hd.le))
  rw [one_div δ, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos hd]

lemma log_scale (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1/2) :
    1/2 ≤ n * Real.log (n / δ) :=
  (log_lower hn hd hd1).trans (le_mul_of_one_le_left
    (by linarith [log_lower hn hd hd1]) hn)

lemma cover_clock (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1/2)
    {u : ℕ} (hu : 2 * n * log (n/δ) ≤ u) :
    n * exp (-(u : ℝ) / n) ≤ δ/2 := by
  have hn' := zero_lt_one.trans_le hn
  have h2 : log 2 ≤ log (n/δ) :=
    log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have h' : 2 * log (n/δ) ≤ u / n := (le_div_iff₀ hn').mpr (by linarith)
  rw [← Real.log_le_log_iff (by positivity) (by positivity : 0 < δ / 2),
     log_mul hn'.ne' (exp_pos _).ne',log_exp,log_div hd.ne' (by norm_num),neg_div]
  rw [log_div hn'.ne' hd.ne'] at h' h2
  linarith

lemma tail_clock (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hR : 0 < R) (ha : 0 < A)
    {v : ℕ} (hv : (4+2*R)*A*n*log (n/δ) ≤ v) :
    exp (-(v : ℝ)/(A*n)) * (n*R) ≤ (δ/2)^2 := by
  have hn' := zero_lt_one.trans_le hn
  have h2 : log 2 ≤ log (n/δ) :=
    log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  have h' : (4+2*R) * log (n/δ) ≤ v / (A*n) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h'' : log R ≤ 2*R*log (n/δ) := by
    linarith [mul_le_mul_of_nonneg_left (log_lower hn hd hd1) hR.le,log_le_sub_one_of_pos hR]
  rw [← Real.log_le_log_iff (by positivity) (by positivity : 0 < (δ / 2)^2),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_mul hn'.ne' hR.ne',
    log_pow,log_div hd.ne' (by norm_num),neg_div]
  rw [log_div hn'.ne' hd.ne'] at h' h'' h2
  push_cast
  linarith [log_nonneg hn]

lemma split_clock (hn : 1 ≤ n) (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hR : 0 < R) (ha : 0 < A)
    {t : ℕ} (ht : threshold A R * n * log (n/δ) ≤ t) :
    ∃ u v : ℕ, t = v + u ∧ n * exp (-(u : ℝ) / n) ≤ δ/2 ∧
      exp (-(v : ℝ)/(A*n)) * (n*R) ≤ (δ/2)^2 := by
  have hh := log_scale hn hd hd1
  let u := ⌈2*n*log (n/δ)⌉₊
  have hu : (u : ℝ) ≤ 4*n*log (n/δ) := by
    apply (Nat.ceil_lt_add_one (show 0 ≤ 2*n*log (n/δ) by linarith)).le.trans
    linarith
  have hL : 0 < log (n/δ) := by linarith [log_lower hn hd hd1]
  have hn' := zero_lt_one.trans_le hn
  have hp : 0 ≤ (4+2*R)*A*n*log (n/δ) := by positivity
  unfold threshold at ht
  have hut : u ≤ t := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  refine ⟨u,t-u,(Nat.sub_add_cancel hut).symm,cover_clock hn hd hd1 (Nat.le_ceil _),
    tail_clock hn hd hd1 hR ha ?_⟩
  rw [Nat.cast_sub hut]
  linarith

end Thermal
