import Mathlib

/-!
# Closed walks on a balanced three-color interaction

Write the rows of a stochastic matrix with zero diagonal in terms of
their first off-diagonal entries. The trace estimate below follows from
an explicit matrix recurrence. It uses no choice of eigenbasis.
-/

open Matrix
noncomputable section
namespace Rising.Three

def kernel (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,x,1-x; y,0,1-y; z,1-z,0]

def delta (x y z : ℝ) := x*(1-y)*z+(1-x)*y*(1-z)

theorem cycle_balance {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ab : a*x=b*y) (ac : a*(1-x)=c*z) (bc : b*(1-y)=c*(1-z)) :
    x*(1-y)*z = (1-x)*y*(1-z) := by
  apply mul_left_cancel₀ (show a*b*c ≠ 0 by positivity)
  calc
    _ = (a*x)*(b*(1-y))*(c*z) := by ring
    _ = _ := by rw [ab,bc,← ac]; ring

theorem roots {x y z : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hz : 0 < z ∧ z < 1) (bal : x*(1-y)*z = (1-x)*y*(1-z)) :
    ∃ r s : ℝ, 0 < s ∧ s ≤ r ∧ r < 1 ∧ r+s=1 ∧ r*s=delta x y z := by
  have aux (t : ℝ) (ht : 0 < t ∧ t < 1) : 0 < t*(1-t) ∧ t*(1-t) ≤ 1/4 := by
    exact ⟨mul_pos ht.1 (sub_pos.mpr ht.2),by nlinarith [sq_nonneg (t-1/2)]⟩
  have he : delta x y z ^ 2 = 4 * (x*(1-x))*(y*(1-y))*(z*(1-z)) := by
    unfold delta
    linarith only [congrArg (fun t : ℝ => t^2) (sub_eq_zero.mpr bal)]
  have hd : 0 < delta x y z := by
    unfold delta
    exact add_pos (mul_pos (mul_pos hx.1 (sub_pos.mpr hy.2)) hz.1)
      (mul_pos (mul_pos (sub_pos.mpr hx.2) hy.1) (sub_pos.mpr hz.2))
  have hb : delta x y z ^ 2 ≤ 4 * (1/4) * (1/4) * (1/4) := by
    rw [he]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (aux x hx).2 (by norm_num))
      (aux y hy).2 (aux y hy).1.le (by norm_num))
      (aux z hz).2 (aux z hz).1.le (by norm_num)
  have ha : 0 ≤ 1-4*delta x y z := by nlinarith
  let t := Real.sqrt (1-4*delta x y z)
  have ht : t^2 = 1-4*delta x y z := Real.sq_sqrt ha
  have hp : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t < 1 := by nlinarith only [ht,hd,hp]
  refine ⟨(1+t)/2,(1-t)/2,by linarith,by linarith,by linarith,by ring,?_⟩
  nlinarith only [ht]

theorem recurrence (x y z : ℝ) :
    kernel x y z ^ 3 = (1-delta x y z) • kernel x y z + delta x y z • (1:Matrix _ _ ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kernel,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ,delta] <;> ring

theorem trace_step (x y z : ℝ) (n : ℕ) :
    (kernel x y z ^ (n+3)).trace =
      (1-delta x y z)*(kernel x y z ^ (n+1)).trace +
        delta x y z*(kernel x y z ^ n).trace := by
  rw [pow_add,recurrence,mul_add,mul_smul_comm,mul_smul_comm,Matrix.mul_one,
    trace_add,trace_smul,trace_smul,pow_succ]
  rfl

theorem scalar_step {r s d : ℝ} (hrs : r+s=1) (hd : r*s=d) (n : ℕ) :
    (-r)^(n+3) = (1-d)*(-r)^(n+1) + d*(-r)^n := by
  have he : s = 1-r := by linarith
  rw [← hd,he,pow_add,pow_succ]
  ring

theorem power_trace (x y z : ℝ) {r s : ℝ} (hrs : r+s=1) (hd : r*s=delta x y z)
    (n : ℕ) : (kernel x y z ^ n).trace = 1+(-r)^n+(-s)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [Matrix.trace,Fin.sum_univ_succ]
    | 1 =>
      simp [Matrix.trace,kernel,Fin.sum_univ_succ]
      linarith
    | 2 =>
      have ht : (kernel x y z ^ 2).trace = 2-2*delta x y z := by
        simp [Matrix.trace,kernel,pow_two,Fin.sum_univ_succ,delta]
        ring
      rw [ht,← hd]
      nlinarith only [congrArg (fun x : ℝ => x^2) hrs]
    | n+3 =>
      rw [trace_step,ih (n+1) (by omega),ih n (by omega),scalar_step hrs hd n,
          scalar_step (r := s) (s := r) (d := delta x y z) (by linarith) (by rw [mul_comm,hd]) n]
      ring

theorem cycles {x y z : ℝ} (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1)
    (hz : 0 < z ∧ z < 1) (bal : x*(1-y)*z = (1-x)*y*(1-z)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ n : ℕ, |(kernel x y z ^ (n+1)).trace - 1| ≤ r^n := by
  obtain ⟨r,s,hs,hsr,hr,he,hd⟩ := roots hx hy hz bal
  have hr' := hs.trans_le hsr
  refine ⟨r,hr',hr,fun n => ?_⟩
  rw [power_trace x y z he hd,show ∀ a b : ℝ, 1+a+b-1 = a+b by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_pow,abs_pow,abs_neg,abs_neg,abs_of_pos hr',abs_of_pos hs,pow_succ,pow_succ]
  calc
    _ ≤ r^n*r + r^n*s :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsr n) hs.le)
    _ = _ := by rw [← mul_add,he,mul_one]

end Rising.Three
end

