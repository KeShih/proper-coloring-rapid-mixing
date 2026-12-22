import ClassKernel

/-!
# A path and a closed walk for class-symmetric messages

Subtracting a constant row at the first step gives a summable error
even when the palette is not bounded.
-/

open Finset
open Rising.Rows
noncomputable section
namespace Rising.Classes
namespace Channel

variable {X : Type*} [Fintype X] [DecidableEq X]

def path : List (Channel X) → (X → ℝ) → X → ℝ
  | [], f => f
  | C :: t, f => C.act (path t f)

theorem path_contract (t : List (Channel X)) {g : X → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hg : osc g d) :
    osc (path t g) ((1/2 : ℝ)^t.length*d) := by
  induction t with
  | nil => simpa [path] using hg
  | cons C t ih =>
    rw [path,List.length_cons,pow_succ',mul_assoc]
    exact C.contract (by positivity) ih

def col (i j : X) : ℝ := if j = i then 1 else 0

omit [Fintype X] in
theorem col_bound (i : X) : osc (col i) 1 := by
  intro j k
  unfold col
  split <;> split <;> norm_num

theorem preserve_const (C : Channel X) (i : X) (c : ℝ) :
    C.act (fun _ => c) i = c := by
  rw [act,mean,← sum_mul,stochastic,one_mul]

theorem columns (t : List (Channel X)) (x : X) : ∑ i, path t (col i) x = 1 := by
  induction t generalizing x with
  | nil => simp [col,path]
  | cons C t ih =>
    simp only [path,act,mean]
    rw [sum_comm]
    simp only [← mul_sum,ih,mul_one,C.stochastic]

theorem marked_row (C : Channel X) (t : List (Channel X)) (i : X) :
    |path (C::t) (col i) i - mean C.u (path t (col i))| ≤
      C.u (C.perm i) * (1/2:ℝ)^t.length := by
  have hg := path_contract t (by norm_num) (col_bound i)
  rw [mul_one] at hg
  rw [abs_le,path,act]
  constructor
  · have hn := C.row_change (C.perm i) (by positivity) (osc_neg hg)
    rw [mean_neg,mean_neg] at hn
    linarith only [hn]
  · exact C.row_change _ (by positivity) hg

theorem cycle (C : Channel X) (t : List (Channel X)) :
    |(∑ i, path (C::t) (col i) i) - 1| ≤ (1/2 : ℝ)^t.length := by
  have hu : (∑ i, mean C.u (path t (col i))) = 1 := by
    unfold mean
    rw [sum_comm]
    simp only [← mul_sum,columns,mul_one,C.law.sum]
  have hb : (∑ i, C.u (C.perm i)) = 1 := (Equiv.sum_comp C.perm C.u).trans C.law.sum
  calc
    _ = |∑ i, (path (C::t) (col i) i - mean C.u (path t (col i)))| := by
      rw [sum_sub_distrib,hu]
    _ ≤ ∑ i, C.u (C.perm i)*(1/2:ℝ)^t.length :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => C.marked_row t i)
    _ = _ := by rw [← sum_mul,hb,one_mul]

end Channel
end Rising.Classes
end

