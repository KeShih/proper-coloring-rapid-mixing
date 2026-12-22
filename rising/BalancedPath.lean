import Mathlib

/-!
# Integrating the internal vertices of a path

The functions in this file integrate one coordinate at a time. The next
alphabet may be different from the current alphabet, and zero masses are
allowed. Both marginals are fixed by the uncentered edge table.
-/

open Finset
noncomputable section
namespace Rising.Balanced

universe u
variable {A B : Type u} [Fintype A] [Fintype B]

structure Edge (p : A → ℝ) (q : B → ℝ) (M : A → B → ℝ) : Prop where
  left : ∑ i, p i = 1
  right : ∑ j, q j = 1
  nonneg : ∀ j, 0 ≤ q j
  table : ∀ i j, 0 ≤ M i j ∧ M i j ≤ 3/2
  row : ∀ i, ∑ j, q j * M i j = 1
  col : ∀ j, ∑ i, p i * M i j = 1

def push (q : B → ℝ) (M : A → B → ℝ) (g : B → ℝ) (i : A) : ℝ :=
  ∑ j, q j * (M i j - 1) * g j

variable {p : A → ℝ} {q : B → ℝ} {M : A → B → ℝ}

theorem Edge.center (h : Edge p q M) (j : B) :
    ∑ i, p i * (M i j - 1) = 0 := by
  simp only [mul_sub, mul_one,sum_sub_distrib,h.col,h.left,sub_self]

theorem Edge.pushed_center (h : Edge p q M) (g : B → ℝ) :
    ∑ i, p i * push q M g i = 0 := by
  simp only [push,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  calc
    _ = (∑ i, p i * (M i j - 1)) * (q j * g j) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h.center,zero_mul]

theorem Edge.contract (h : Edge p q M) {g : B → ℝ} {C : ℝ}
    (hz : ∑ j, q j * g j = 0) (hb : ∀ j, |g j| ≤ C) (i : A) :
    |push q M g i| ≤ C / 2 := by
  have ha : push q M g i = ∑ j, q j * (M i j - 3/2) * g j := by
    unfold push
    rw [← sub_eq_zero,← sum_sub_distrib]
    calc
      _ = (∑ j, q j * g j) / 2 := by
        rw [sum_div]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hz,zero_div]
  rw [ha]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, q j * (3/2 - M i j) * C := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (h.nonneg j),
          abs_of_nonpos (sub_nonpos.mpr (h.table i j).2),neg_sub]
      exact mul_le_mul_of_nonneg_left (hb j)
        (mul_nonneg (h.nonneg j) (sub_nonneg.mpr (h.table i j).2))
    _ = C / 2 := by
      rw [← sum_mul]
      simp only [mul_sub,sum_sub_distrib,← sum_mul,h.row,h.right]
      ring

/-- A path with one free spin and a fixed far endpoint. The length is one
plus the number of internal vertices. -/
inductive Path : {X : Type u} → [Fintype X] → (X → ℝ) → ℕ → (X → ℝ) → Prop
  | last {X Y : Type u} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
      {M : X → Y → ℝ} (e : Edge p q M) (j : Y) : Path p 0 (fun i => M i j - 1)
  | step {X Y : Type u} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
      {M : X → Y → ℝ} {g : Y → ℝ} {k : ℕ} (e : Edge p q M) (path : Path q k g) :
      Path p (k+1) (push q M g)

theorem Path.bound {g : A → ℝ} {k : ℕ} (hp : Path p k g) :
    (∑ i, p i * g i) = 0 ∧ ∀ i, |g i| ≤ (1/2 : ℝ)^k := by
  induction hp with
  | last e j =>
    refine ⟨e.center j, fun i => ?_⟩
    rw [pow_zero,abs_le]
    have ht := e.table i j
    constructor <;> linarith
  | step e _ ih =>
    refine ⟨e.pushed_center _, fun i => ?_⟩
    rw [pow_succ,mul_one_div]
    exact e.contract ih.1 ih.2 i

end Rising.Balanced

