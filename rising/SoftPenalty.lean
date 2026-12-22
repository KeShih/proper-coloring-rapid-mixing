import ClassTrace

/-!
# Arbitrary doubly substochastic penalties

The update takes a law with atoms at most one third, subtracts the
corresponding row of a penalty table, and normalizes. The row sums
control oscillation. The column sums control the cost of closing a walk.
-/

open Finset Rising.Rows
noncomputable section
namespace Rising.Penalty

variable {X : Type*} [Fintype X]

structure Edge (X : Type*) [Fintype X] where
  u : X → ℝ
  law : Classes.Law3 u
  P : X → X → ℝ
  nn : ∀ i j, 0 ≤ P i j
  rs : ∀ i, ∑ j, P i j ≤ 1
  cs : ∀ j, ∑ i, P i j ≤ 1

theorem same_mass (a b : X → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {r : ℝ} (sa : ∑ i, a i = r) (sb : ∑ i, b i = r)
    {g : X → ℝ} {d : ℝ} (hg : osc g d) :
    mean a g - mean b g ≤ r*d := by
  by_cases hr : 0 < r
  · have h : ∑ i, a i * (∑ j, b j * (g i-g j)) ≤ ∑ i, a i * (∑ j, b j * d) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg i j) (hb _)) (ha _)
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sa,sb] at h
    unfold mean
    apply le_of_mul_le_mul_left _ hr
    have he : ∑ i, a i * (r * g i) = r * ∑ i, a i * g i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [he,← mul_sub] at h
    exact h
  · have hz : r = 0 := le_antisymm (not_lt.mp hr) (sa ▸ sum_nonneg (fun i _ => ha i))
    have az (i) : a i = 0 := le_antisymm
      ((single_le_sum (f := a) (fun j _ => ha j) (mem_univ i)).trans (sa.trans hz).le) (ha i)
    have bz (i) : b i = 0 := le_antisymm
      ((single_le_sum (f := b) (fun j _ => hb j) (mem_univ i)).trans (sb.trans hz).le) (hb i)
    simp [mean,az,bz,hz]

namespace Edge

variable (C : Edge X)

def loss (i : X) := ∑ j, C.P i j * C.u j

def row (i j : X) := (C.u j - C.P i j * C.u j) / (1-C.loss i)

def act (g : X → ℝ) (i : X) := mean (C.row i) g

theorem entry (i j : X) : C.P i j ≤ 1 :=
  (single_le_sum (f := C.P i) (fun k _ => C.nn i k) (mem_univ j)).trans (C.rs _)

theorem bounds (i : X) : 0 ≤ C.loss i ∧ C.loss i ≤ 1/3 := by
  refine ⟨sum_nonneg fun j _ => mul_nonneg (C.nn i j) (C.law.nn _),?_⟩
  calc
    _ ≤ ∑ j, C.P i j * (1/3:ℝ) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (C.law.cap j) (C.nn _ _)
    _ ≤ _ := by rw [← sum_mul];linarith only [C.rs i]

theorem closed : ∑ i, C.loss i ≤ 1 := by
  unfold loss
  rw [sum_comm]
  calc
    _ ≤ ∑ j, C.u j := sum_le_sum fun j _ => by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (C.law.nn j) (C.cs j)
    _ = _ := C.law.sum

theorem pos (i : X) : 0 < 1-C.loss i := by linarith only [(C.bounds i).2]

theorem stochastic (i : X) : ∑ j, C.row i j = 1 := by
  unfold row
  rw [← sum_div,sum_sub_distrib,C.law.sum]
  exact div_self (C.pos i).ne'

theorem nonneg (i j : X) : 0 ≤ C.row i j :=
  div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left (C.law.nn j) (C.entry i j))) (C.pos i).le

theorem cancel (i j : X) : (1-C.loss i)*C.row i j = C.u j - C.P i j * C.u j :=
  mul_div_cancel₀ _ (C.pos i).ne'

def rest (i j : X) := C.u j - (2/3:ℝ)*C.row i j

theorem rest_nn (i j : X) : 0 ≤ C.rest i j := by
  have h : (2/3:ℝ)*C.row i j ≤ (1-C.loss i)*C.row i j :=
    mul_le_mul_of_nonneg_right (by linarith only [(C.bounds i).2]) (C.nonneg _ _)
  rw [C.cancel] at h
  exact sub_nonneg.mpr (h.trans (sub_le_self _ (mul_nonneg (C.nn _ _) (C.law.nn _))))

theorem rest_total (i : X) : ∑ j, C.rest i j = 1/3 := by
  unfold rest
  rw [sum_sub_distrib,← mul_sum,C.law.sum,C.stochastic]
  norm_num

theorem contract {g : X → ℝ} {d : ℝ} (hg : osc g d) : osc (C.act g) (1/2*d) := by
  intro i j
  have h := same_mass _ _ (C.rest_nn j) (C.rest_nn i) (C.rest_total j) (C.rest_total i) hg
  unfold act mean
  simp only [mean,rest,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum] at h
  linarith only [h]

theorem row_change (i : X) {g : X → ℝ} {d : ℝ} (hg : osc g d) :
    mean (C.row i) g - mean C.u g ≤ C.loss i*d := by
  have hp : ∑ j, C.loss i * C.row i j = C.loss i := by
    rw [← mul_sum,C.stochastic,mul_one]
  have h := same_mass (fun j => C.loss i * C.row i j) (fun j => C.P i j * C.u j)
    (fun j => mul_nonneg (C.bounds i).1 (C.nonneg i j))
    (fun j => mul_nonneg (C.nn i j) (C.law.nn _)) hp (rfl : _ = C.loss i) hg
  refine le_trans (le_of_eq ?_) h
  unfold mean
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by
    rw [← sub_mul,← sub_mul]
    congr 1
    linarith only [C.cancel i j]

end Edge
end Rising.Penalty
end
