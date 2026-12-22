import RowProjection

/-!
# A color that belongs to a class of size at least three

Each cavity distribution has mass at most one third on any one color.
Zeros are allowed. Suppressing a single entry defines a stochastic
kernel of oscillation norm at most one half.
-/

open Finset
open Rising.Rows
noncomputable section
namespace Rising.Classes

variable {X : Type*} [Fintype X] [DecidableEq X]

structure Law3 (u : X → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  sum : ∑ i, u i = 1
  cap : ∀ i, u i ≤ 1/3

omit [DecidableEq X] in
theorem by_class {u : X → ℝ} (nn : ∀ i, 0 ≤ u i) (su : ∑ i, u i = 1)
    (cl : ∀ i, ∃ s : Finset X, 3 ≤ s.card ∧ ∀ j ∈ s, u j = u i) : Law3 u := by
  refine ⟨nn,su,fun i => ?_⟩
  obtain ⟨s,hs,he⟩ := cl i
  have hc : (3:ℝ) ≤ s.card := by exact_mod_cast hs
  have h : (3:ℝ)*u i ≤ 1 := calc
    _ ≤ (s.card:ℝ)*u i := mul_le_mul_of_nonneg_right hc (nn i)
    _ = ∑ j ∈ s, u j := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun j hj => (he j hj).symm
    _ ≤ ∑ j, u j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => nn j)
    _ = 1 := su
  linarith

structure Channel (X : Type*) [Fintype X] where
  u : X → ℝ
  law : Law3 u
  p : ℝ
  p0 : 0 ≤ p
  p1 : p ≤ 1
  perm : Equiv.Perm X

namespace Channel

variable (C : Channel X)

def denom (i : X) := 1-C.p*C.u i

def row (i j : X) := (C.u j - if j = i then C.p*C.u i else 0) / C.denom i

def act (g : X → ℝ) (i : X) := mean (C.row (C.perm i)) g

omit [DecidableEq X] in
theorem bounds (i : X) : 2/3 ≤ C.denom i ∧ C.denom i ≤ 1 := by
  unfold denom
  have h : C.p*C.u i ≤ C.u i := mul_le_of_le_one_left (C.law.nn i) C.p1
  constructor
  · linarith only [C.law.cap i,h]
  · exact sub_le_self _ (mul_nonneg C.p0 (C.law.nn i))

omit [DecidableEq X] in
theorem pos (i : X) : 0 < C.denom i := lt_of_lt_of_le (by norm_num) (C.bounds i).1

theorem stochastic (i : X) : ∑ j, C.row i j = 1 := by
  unfold row
  rw [← sum_div,sum_sub_distrib,C.law.sum,sum_ite_eq',if_pos (mem_univ _)]
  exact div_self (C.pos i).ne'

theorem half (i j : X) : 0 ≤ C.row i j ∧ C.row i j ≤ 1/2 := by
  unfold row
  constructor
  · refine div_nonneg ?_ (C.pos _).le
    split
    · subst j
      exact sub_nonneg.mpr (mul_le_of_le_one_left (C.law.nn i) C.p1)
    · simp [C.law.nn]
  · rw [div_le_iff₀ (C.pos _)]
    have h : 0 ≤ if j = i then C.p*C.u i else 0 := by
      split
      · exact mul_nonneg C.p0 (C.law.nn i)
      · exact le_rfl
    linarith only [(C.bounds i).1,C.law.cap j,h]

omit [DecidableEq X] in
theorem single_drop (a b g : X → ℝ) (i : X) {w d : ℝ}
    (ha : ∑ j, a j = 1) (hb : ∑ j, b j = 1)
    (hp : ∀ j, j ≠ i → b j ≤ a j) (hl : b i - a i ≤ w)
    (hd : 0 ≤ d) (hg : osc g d) :
    mean a g - mean b g ≤ w*d := by
  classical
  have hh : ∑ j, (a j - b j) = 0 := by rw [sum_sub_distrib,ha,hb,sub_self]
  have he : mean a g - mean b g = ∑ j, (a j-b j)*(g j-g i) := by
    simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,ha,hb,sub_mul]
    ring
  rw [he,← add_sum_erase _ _ (mem_univ i),sub_self,mul_zero,zero_add]
  calc
    _ ≤ ∑ j ∈ univ.erase i, (a j-b j)*d :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hg j i)
        (sub_nonneg.mpr (hp j (mem_erase.mp hj).1))
    _ ≤ _ := by
      rw [← sum_mul]
      rw [← add_sum_erase _ _ (mem_univ i)] at hh
      exact mul_le_mul_of_nonneg_right (by linarith only [hh,hl]) hd

theorem ordered {i j : X} (he : C.u j ≤ C.u i) {g : X → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hg : osc g d) :
    mean (C.row i) g - mean (C.row j) g ≤ 1/2*d := by
  refine single_drop _ _ _ i (C.stochastic _) (C.stochastic _) ?_ ?_ hd hg
  · intro k hk
    have h : C.denom i ≤ C.denom j :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left he C.p0) _
    rw [row,row,if_neg hk,sub_zero]
    refine le_trans (div_le_div_of_nonneg_right ?_ (C.pos j).le)
      (div_le_div_of_nonneg_left (C.law.nn k) (C.pos i) h)
    apply sub_le_self
    split
    · exact mul_nonneg C.p0 (C.law.nn j)
    · exact le_rfl
  · exact (sub_le_self _ (C.half i i).1).trans (C.half j i).2

theorem row_change (i : X) {g : X → ℝ} {d : ℝ} (hd : 0 ≤ d) (hg : osc g d) :
    mean (C.row i) g - mean C.u g ≤ C.u i*d := by
  refine single_drop _ _ _ i (C.stochastic _) C.law.sum ?_
    (sub_le_self _ (C.half i i).1) hd hg
  intro j hj
  rw [row,if_neg hj,sub_zero,le_div_iff₀ (C.pos _)]
  exact mul_le_of_le_one_right (C.law.nn j) (C.bounds i).2

omit [DecidableEq X] [Fintype X] in
theorem osc_neg {g : X → ℝ} {d : ℝ} (hg : osc g d) : osc (fun x => -g x) d := by
  intro x y
  simpa [add_comm] using hg y x

omit [DecidableEq X] in
theorem mean_neg (u g : X → ℝ) : mean u (fun x => -g x) = -mean u g := by
  simp [mean]

theorem contract {g : X → ℝ} {d : ℝ} (hd : 0 ≤ d) (hg : osc g d) :
    osc (C.act g) (1/2*d) := by
  intro i j
  unfold act
  rcases le_total (C.u (C.perm j)) (C.u (C.perm i)) with he|he
  · exact C.ordered he hd hg
  · have h := C.ordered he hd (osc_neg hg)
    rw [mean_neg,mean_neg] at h
    linarith only [h]

end Channel
end Rising.Classes
end

