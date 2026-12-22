import SoftPenalty

/-!
# An edge with a single possible exception in each row and column

Masses at the receiving site are at most a third. A row has enough
normalizing mass and any two rows have a common part. Closing the
path uses a lower bound on the last two steps.
-/

open Finset Rising.Rows
noncomputable section
namespace Rising.WeightedClass

variable {X : Type*} [Fintype X] [DecidableEq X]

structure Edge (X : Type*) [Fintype X] (a : ℝ) where
  u : X → ℝ
  law : Classes.Law3 u
  T : X → X → ℝ
  nn : ∀ i j, 0 ≤ T i j
  bounded : ∀ i j, T i j ≤ 1
  positive : 0 < a
  unit : a ≤ 1
  rows : ∀ i, ∃ k, ∀ j, j ≠ k → a ≤ T i j
  cols : ∀ j, ∃ k, ∀ i, i ≠ k → a ≤ T i j

variable {a : ℝ}

namespace Edge

variable (C : Edge X a)

def norm (i : X) := ∑ j, C.u j * C.T i j

def row (i j : X) := C.u j * C.T i j / C.norm i

def act (g : X → ℝ) (i : X) := mean (C.row i) g

omit [DecidableEq X] in
theorem upper (i : X) : C.norm i ≤ 1 := by
  calc
    _ ≤ ∑ j, C.u j := sum_le_sum fun j _ =>
      mul_le_of_le_one_right (C.law.nn _) (C.bounded _ _)
    _ = _ := C.law.sum

theorem lower (i : X) : 2*a/3 ≤ C.norm i := by
  obtain ⟨k,hk⟩ := C.rows i
  have h : ∑ j, (C.u j * a - if j = k then C.u k * a else 0) ≤ C.norm i :=
    sum_le_sum fun j _ => by
      split
      · next hj =>
        rw [hj,sub_self]
        exact mul_nonneg (C.law.nn _) (C.nn _ _)
      · next hj =>
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (hk j hj) (C.law.nn _)
  rw [sum_sub_distrib,← sum_mul,C.law.sum,sum_ite_eq',if_pos (mem_univ _)] at h
  linarith only [h,mul_le_mul_of_nonneg_right (C.law.cap k) C.positive.le]

theorem pos (i : X) : 0 < C.norm i :=
  lt_of_lt_of_le (by have := C.positive; positivity) (C.lower i)

theorem nn_row (i j : X) : 0 ≤ C.row i j :=
  div_nonneg (mul_nonneg (C.law.nn _) (C.nn _ _)) (C.pos i).le

theorem stochastic (i : X) : ∑ j, C.row i j = 1 := by
  unfold row
  rw [← sum_div]
  exact div_self (C.pos i).ne'

theorem good (i j : X) (h : a ≤ C.T i j) : C.u j * a ≤ C.row i j := by
  rw [row,le_div_iff₀ (C.pos _)]
  exact (mul_le_of_le_one_right (mul_nonneg (C.law.nn _) C.positive.le)
    (C.upper _)).trans (mul_le_mul_of_nonneg_left h (C.law.nn _))

def core (k l j : X) := if j = k ∨ j = l then (0:ℝ) else C.u j * a

theorem core_nn (k l j : X) : 0 ≤ C.core k l j := by
  unfold core
  split
  · exact le_rfl
  · exact mul_nonneg (C.law.nn _) C.positive.le

theorem core_bound (k l : X) : a/3 ≤ ∑ j, C.core k l j := by
  have h : ∑ j, (C.u j * a - (if j = k then C.u k * a else 0) -
        (if j = l then C.u l * a else 0)) ≤ ∑ j, C.core k l j := by
    apply sum_le_sum
    intro j _
    by_cases hk : j = k
    · subst j
      simp only [core,true_or,if_true,sub_self]
      split
      · exact sub_nonpos.mpr (mul_nonneg (C.law.nn l) C.positive.le)
      · simp
    · by_cases hl : j = l
      · subst j
        simp [core,hk]
      · simp [core,hk,hl]
  simp only [sum_sub_distrib,← sum_mul,C.law.sum,sum_ite_eq',mem_univ,if_true] at h
  linarith only [h,mul_le_mul_of_nonneg_right (C.law.cap k) C.positive.le,
    mul_le_mul_of_nonneg_right (C.law.cap l) C.positive.le]

theorem common (i j : X) :
    ∃ w : X → ℝ, a/3 ≤ ∑ x, w x ∧
      (∀ x, w x ≤ C.row i x) ∧ (∀ x, w x ≤ C.row j x) := by
  obtain ⟨k,hk⟩ := C.rows i
  obtain ⟨l,hl⟩ := C.rows j
  refine ⟨C.core k l,C.core_bound k l,fun x => ?_,fun x => ?_⟩
  · rw [core]
    split
    · exact C.nn_row _ _
    · next hx => exact C.good _ _ (hk _ fun e => hx (Or.inl e))
  · rw [core]
    split
    · exact C.nn_row _ _
    · next hx => exact C.good _ _ (hl _ fun e => hx (Or.inr e))

theorem contract {g : X → ℝ} {d : ℝ} (hg : osc g d) :
    osc (C.act g) ((1-a/3)*d) := by
  intro i j
  obtain ⟨w,hw,hx,hy⟩ := C.common i j
  have h := Penalty.same_mass (fun x => C.row i x - w x) (fun x => C.row j x - w x)
    (fun x => sub_nonneg.mpr (hx x)) (fun x => sub_nonneg.mpr (hy x))
    (show ∑ x, (C.row i x - w x) = 1 - ∑ x, w x by rw [sum_sub_distrib,C.stochastic])
    (by rw [sum_sub_distrib,C.stochastic]) hg
  have hd : 0 ≤ d := (sub_self (g i)) ▸ hg i i
  unfold act mean
  simp only [mean,sub_mul,sum_sub_distrib] at h
  linarith only [h,mul_le_mul_of_nonneg_right hw hd]

theorem pair (D : Edge X a) (i j : X) :
    D.u j * (a^2/3) ≤ ∑ k, C.row i k * D.row k j := by
  obtain ⟨x,hx⟩ := C.rows i
  obtain ⟨y,hy⟩ := D.cols j
  calc
    _ = a/3 * (D.u j * a) := by ring
    _ ≤ (∑ k, C.core x y k) * (D.u j * a) :=
      mul_le_mul_of_nonneg_right (C.core_bound x y) (mul_nonneg (D.law.nn _) C.positive.le)
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro k _
      unfold core
      split
      · rw [zero_mul]
        exact mul_nonneg (C.nn_row _ _) (D.nn_row _ _)
      · next hk =>
        exact mul_le_mul (C.good _ _ (hx _ fun e => hk (Or.inl e)))
          (D.good _ _ (hy _ fun e => hk (Or.inr e)))
          (mul_nonneg (D.law.nn _) C.positive.le) (C.nn_row _ _)

def path : List (Edge X a) → (X → ℝ) → X → ℝ
  | [], f => f
  | A :: t, f => A.act (path t f)

theorem along (t : List (Edge X a)) {g : X → ℝ} {d : ℝ} (hg : osc g d) :
    osc (path t g) ((1-a/3)^t.length*d) := by
  induction t with
  | nil => simpa [path] using hg
  | cons A t ih =>
    rw [path,List.length_cons,pow_succ',mul_assoc]
    exact A.contract ih

theorem monotone (t : List (Edge X a)) {g : X → ℝ} {d : ℝ}
    (hg : ∀ i, d ≤ g i) (i : X) : d ≤ path t g i := by
  induction t generalizing i with
  | nil => exact hg i
  | cons A t ih =>
    rw [path,act,mean]
    calc
      _ = ∑ j, A.row i j*d := by rw [← sum_mul,A.stochastic,one_mul]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _) (A.nn_row _ _)

theorem trace (D : Edge X a) (t : List (Edge X a)) :
    a^2/3 ≤ ∑ i, path (t ++ [C,D]) (Classes.Channel.col i) i := by
  have h (i j : X) : D.u i*(a^2/3) ≤ path (t ++ [C,D]) (Classes.Channel.col i) j := by
    induction t generalizing j with
    | nil =>
      simp only [List.nil_append,path,act,mean,Classes.Channel.col]
      simpa [mul_ite] using C.pair D j i
    | cons A t ih =>
      rw [List.cons_append,path,act,mean]
      calc
        _ = ∑ k, A.row j k*(D.u i*(a^2/3)) := by rw [← sum_mul,A.stochastic,one_mul]
        _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih _) (A.nn_row _ _)
  calc
    _ = ∑ i, D.u i * (a^2/3) := by rw [← sum_mul,D.law.sum,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => h _ _

end Edge
end Rising.WeightedClass
end
