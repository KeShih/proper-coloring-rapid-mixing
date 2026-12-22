import Optimal.SmallScalar
import Thermal.Mean

/-! Entropy of a rare state compared with the entropy on a heavier conditional fiber. -/
open Optimal (phi smallDiff smallDiff_upper smallDiff_sqrt)
open Real (sqrt log)
noncomputable section
namespace Thermal

def hell (t m : ℝ) := (sqrt t - sqrt m)^2

lemma hell_nn (t m : ℝ) : 0 ≤ hell t m := sq_nonneg _

lemma diff_eq (t a : ℝ) : smallDiff t a = t * (log t - log a) - t + a := by
  unfold smallDiff phi
  ring

lemma large_hell {t m : ℝ} (hm : 0 < m) (ht : 4*m ≤ t) : t ≤ 4 * hell t m := by
  have ht0 : 0 < t := by linarith
  have hs : 2 * sqrt m ≤ sqrt t := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hm.le]
    linarith
  unfold hell
  nlinarith only [Real.sq_sqrt ht0.le, Real.sq_sqrt hm.le, ht,
    mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg t),
    sq_nonneg (sqrt t - 2 * sqrt m),mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg m)]

lemma diff_small {t m : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hu : t ≤ 4*m) :
    smallDiff t m ≤ 16 * hell t m := by
  have h : (sqrt t + sqrt m)^2 ≤ 16 * m := by
    linarith only [sq_nonneg (sqrt t - sqrt m),Real.sq_sqrt ht,Real.sq_sqrt hm.le,hu,hm]
  apply le_of_mul_le_mul_left _ hm
  refine (smallDiff_upper ht hm).trans ?_
  have he : (t - m)^2 = (sqrt t + sqrt m)^2 * hell t m := by
    rw [hell, ← mul_pow, ← sq_sub_sq, Real.sq_sqrt ht, Real.sq_sqrt hm.le]
  rw [he]
  exact (mul_le_mul_of_nonneg_right h (hell_nn t m)).trans_eq (by ring)

lemma diff_bounded {t m N : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (hN : 1 ≤ N) (hu : t ≤ N*m) :
    smallDiff t m ≤ (20 + 4*N) * hell t m := by
  rcases le_total t (4*m) with hl|hl
  · exact (diff_small hm ht hl).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hell_nn _ _))
  have ht0 : 0 < t := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht0 hm)
  rw [Real.log_div ht0.ne' hm.ne'] at hlog
  have he := (div_le_iff₀ hm).mpr hu
  rw [diff_eq]
  linarith only [mul_le_mul_of_nonneg_left (hlog.trans (sub_le_sub_right he _)) ht,
    mul_le_mul_of_nonneg_left (large_hell hm hl) (zero_le_one.trans hN), hl, hm, hell_nn t m]

/-- The factor B is offset by the mass of a heavier neighbor. The proof is
pointwise and requires no limiting argument as B tends to zero. -/
lemma diff_rare {t a m N B : ℝ} {d : ℕ} (hm : 0 < m) (ht : 0 ≤ t) (ha : 0 < a)
    (hN : 1 ≤ N) (hb : 0 < B) (hu : t * B^d ≤ N*m) :
    smallDiff t m ≤ (20+4*N) * hell t m +
      ((d : ℝ)+1) * (smallDiff t a + 4 * (hell a m / B)) := by
  have hd := Nat.cast_nonneg (α := ℝ) d
  have hda := (sq_nonneg _).trans (smallDiff_sqrt ht ha)
  have hq := div_nonneg (hell_nn a m) hb.le
  have hkeep : smallDiff t a ≤ ((d : ℝ)+1) * (smallDiff t a + 4 * (hell a m / B)) := by
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  rcases le_total t (4*m) with hl|hl
  · refine (diff_small hm ht hl).trans (le_trans ?_ (le_add_of_nonneg_right (hda.trans hkeep)))
    exact mul_le_mul_of_nonneg_right (by linarith) (hell_nn _ _)
  have ht0 : 0 < t := by linarith
  have htH := large_hell hm hl
  rcases le_total a (4*m) with hsmall|hlarge
  · have hlog := Real.log_le_sub_one_of_pos (div_pos ha hm)
    rw [Real.log_div ha.ne' hm.ne'] at hlog
    have hlog' : log a - log m ≤ 3 := by linarith [(div_le_iff₀ hm).mpr hsmall]
    refine le_trans ?_ (add_le_add le_rfl hkeep)
    rw [diff_eq, diff_eq]
    linarith only [mul_le_mul_of_nonneg_left hlog' ht, hm, ha, hl, htH,
      mul_nonneg (zero_le_one.trans hN) (hell_nn t m)]
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hlog := Real.log_le_log (mul_pos ht0 (pow_pos hb d)) hu
  rw [Real.log_mul ht0.ne' (pow_pos hb d).ne', Real.log_pow, Real.log_mul hn.ne' hm.ne'] at hlog
  have htlog : -(t * log B) ≤ smallDiff t a + 4 * (hell a m / B) := by
    have h := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos (div_pos ha hb) ht0)) ht
    rw [Real.log_div (div_pos ha hb).ne' ht0.ne', Real.log_div ha.ne' hb.ne',
      sub_mul _ 1,div_mul_cancel₀ _ ht0.ne'] at h
    rw [diff_eq]
    have h' := div_le_div_of_nonneg_right (large_hell hm hlarge) hb.le
    rw [mul_div_assoc] at h'
    linarith
  rw [diff_eq]
  linarith only [mul_le_mul_of_nonneg_left hlog ht,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn) ht,
    mul_le_mul_of_nonneg_left htlog hd, mul_le_mul_of_nonneg_left htH hn.le, hl, hm,
    hell_nn t m, hda, hq]

end Thermal
