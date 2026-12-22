import SoftPenalty

/-!
# A path and a closed walk for class-symmetric messages

Subtracting a constant row at the first step gives a summable error
even when the palette is not bounded.
-/

open Finset
open Rising.Rows
open Rising.Classes.Channel
noncomputable section
namespace Rising.Penalty
namespace Edge

variable {X : Type*} [Fintype X]

def path : List (Edge X) → (X → ℝ) → X → ℝ
  | [], f => f
  | C :: t, f => C.act (path t f)

theorem path_contract (t : List (Edge X)) {g : X → ℝ} {d : ℝ}
    (_hd : 0 ≤ d) (hg : osc g d) :
    osc (path t g) ((1/2 : ℝ)^t.length*d) := by
  induction t with
  | nil => simpa [path] using hg
  | cons C t ih =>
    rw [path,List.length_cons,pow_succ',mul_assoc]
    exact C.contract ih

theorem preserve_const (C : Edge X) (i : X) (c : ℝ) :
    C.act (fun _ => c) i = c := by
  rw [act,mean,← sum_mul,stochastic,one_mul]

variable [DecidableEq X]

theorem columns (t : List (Edge X)) (x : X) : ∑ i, path t (col i) x = 1 := by
  induction t generalizing x with
  | nil => simp [col,path]
  | cons C t ih =>
    simp only [path,act,mean]
    rw [sum_comm]
    simp only [← mul_sum,ih,mul_one,C.stochastic]

theorem marked_row (C : Edge X) (t : List (Edge X)) (i : X) :
    |path (C::t) (col i) i - mean C.u (path t (col i))| ≤
      C.loss i * (1/2:ℝ)^t.length := by
  have hg := path_contract t (by norm_num) (col_bound i)
  rw [mul_one] at hg
  rw [abs_le,path,act]
  constructor
  · have hn := C.row_change i (osc_neg hg)
    rw [mean_neg,mean_neg] at hn
    linarith only [hn]
  · exact C.row_change _ hg

theorem cycle (C : Edge X) (t : List (Edge X)) :
    |(∑ i, path (C::t) (col i) i) - 1| ≤ (1/2 : ℝ)^t.length := by
  have hu : (∑ i, mean C.u (path t (col i))) = 1 := by
    unfold mean
    rw [sum_comm]
    simp only [← mul_sum,columns,mul_one,C.law.sum]
  have hb := C.closed
  calc
    _ = |∑ i, (path (C::t) (col i) i - mean C.u (path t (col i)))| := by
      rw [sum_sub_distrib,hu]
    _ ≤ ∑ i, C.loss i*(1/2:ℝ)^t.length :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => C.marked_row t i)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) hb

end Edge
end Rising.Penalty
end


