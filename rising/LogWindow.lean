import Mathlib

/-!
# Summing small changes in the interaction

The entropy estimate counts exceptional incidences. The other estimates
bound the cost of interpolating all positive tables toward one, returning
to the old law by rejection, and subdividing a complete constraint graph.
-/

open Finset
noncomputable section
namespace Rising.LogWindow

theorem core {b e n s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hs' : s ≤ 1/4)
    (he : e ≤ 2*n+2*b) (hlog : 2*b*Real.log 2 ≤ e*s) :
    b ≤ 4*n*s := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  have ht : 1 / 2 ≤ Real.log 2 := by norm_num at h; linarith only [h]
  linarith only [hlog,mul_le_mul_of_nonneg_left ht hb,
    mul_le_mul_of_nonneg_right he hs,mul_le_mul_of_nonneg_left hs' hb]

variable {E X : Type*}

theorem total [Fintype E] [Fintype X] [DecidableEq X] (cover : E → X)
    (v : E → ℝ) {R : ℝ}
    (h : ∀ i, (∑ e ∈ univ.filter (fun e => cover e = i), v e) ≤ R+1)
    : ∑ e, v e ≤ Fintype.card X * (R+1) := by
  calc
    _ = ∑ i, ∑ e ∈ univ.filter (fun e => cover e = i), v e := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _i : X, (R+1) := sum_le_sum fun i _ => h i
    _ = _ := by simp [mul_add]

theorem heat_bound {s c t : ℝ} (L : ℕ) (hs : 0 ≤ s)
    (hc : 0 < c) (ht : t = min 1 ((1-((1+s)^L)⁻¹)/c)) :
    0 ≤ t ∧ t ≤ 1 ∧ c*t ≤ L*s := by
  have ha : 1 ≤ (1+s)^L := one_le_pow₀ (by linarith)
  have hi := inv_le_one_of_one_le₀ ha
  have hs1 : s/(1+s) ≤ s := div_le_self hs (by linarith)
  have hs2 : s/(1+s) ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+s)).mpr (by linarith)
  have hp := one_add_mul_le_pow (by linarith : -2 ≤ -(s/(1+s))) L
  have hid : 1+ -(s/(1+s))=(1+s)⁻¹ := by
    have h : 0 < 1+s := by positivity
    field_simp
    ring
  rw [hid,inv_pow] at hp
  have hd := mul_le_mul_of_nonneg_left
    hs1 (Nat.cast_nonneg (α:=ℝ) L)
  rw [ht]
  refine ⟨le_min zero_le_one (div_nonneg (by linarith) hc.le),min_le_left _ _,?_⟩
  calc
    _ ≤ c*((1-((1+s)^L)⁻¹)/c) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
    _ ≤ _ := by rw [mul_div_cancel₀ _ hc.ne'];linarith only [hp,hd]

theorem price {x m t A w : ℝ} (hm : 0 < m) (hmx : m ≤ x)
    (hx : x ≤ 1) (ht : 0 ≤ t) (h : 1-x ≤ A*w) :
    0 ≤ Real.log (((1-t)*x+t)/x) ∧
      Real.log (((1-t)*x+t)/x) ≤ t*A/m*w := by
  have hx0 := hm.trans_le hmx
  have e : ((1-t)*x+t)/x = 1+t*(1-x)/x := by
    field_simp
    ring
  rw [e]
  have hz := mul_nonneg ht (sub_nonneg.mpr hx)
  have ho : 1 ≤ 1+t*(1-x)/x := le_add_of_nonneg_right (div_nonneg hz hx0.le)
  refine ⟨Real.log_nonneg ho,?_⟩
  refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ho)).trans ?_
  rw [add_sub_cancel_left,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left hz hm hmx).trans
    (div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left h ht]) hm.le)

theorem product [Fintype E] (a w : E → ℝ) {C T : ℝ}
    (ha : ∀ e, 0 < a e) (hc : 0 ≤ C) (hw : ∑ e, w e ≤ T)
    (h : ∀ e, 0 ≤ Real.log (a e) ∧ Real.log (a e) ≤ C*w e) :
    Real.exp (-(C*T)) ≤ (∏ e, a e)⁻¹ ∧ (∏ e, a e)⁻¹ ≤ 1 := by
  have hpos : 0 < (∏ e, a e)⁻¹ := inv_pos.mpr (prod_pos fun e _ => ha e)
  rw [← Real.log_le_log_iff (Real.exp_pos _) hpos,← Real.log_le_log_iff hpos zero_lt_one,
    Real.log_exp,Real.log_inv,Real.log_prod (fun i _ => (ha i).ne'),Real.log_one]
  have up : ∑ i, Real.log (a i) ≤ C*T := by
    refine (sum_le_sum (s:=univ) fun i _ => (h i).2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hw hc
  exact ⟨neg_le_neg up,neg_nonpos.mpr (sum_nonneg fun i _ => (h i).1)⟩

theorem return_law [Fintype X] (w a : X → ℝ) {z t : ℝ}
    (hz : z ≠ 0) (ht : t ≠ 0) (h : ∑ i, w i*a i = t) (x : X) :
    (w x/z)*a x / (∑ i, (w i/z)*a i) = w x*a x/t := by
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div,h]
  field_simp

theorem retries {p : ℝ} (h : p ≤ 1) (k : ℕ) :
    (1-p)^k ≤ Real.exp (-(k*p)) := by
  rw [← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith [Real.add_one_le_exp (-p)]) k

theorem packed {b n L r g : ℝ} (hb : 2 ≤ b) (hn : 0 < n) (hL : 0 < L)
    (hsize : n ≤ 2*b^2*L) (hg : 2*b^3 ≤ g)
    (h : r ≤ 1+(b-2)/L) : r ≤ 1+g/n := by
  refine h.trans (add_le_add_right ((div_le_div_iff₀ hL hn).mpr ?_) _)
  calc
    _ ≤ b*n := mul_le_mul_of_nonneg_right (by linarith) hn.le
    _ ≤ b*(2*b^2*L) := mul_le_mul_of_nonneg_left hsize (by linarith)
    _ = 2*b^3*L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hg hL.le

end Rising.LogWindow
end
