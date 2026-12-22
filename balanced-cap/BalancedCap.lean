import Mathlib

/-!
# Balanced matrices with entries at most two

The functions in this file integrate one coordinate at a time. The next
alphabet may be different from the current alphabet, and zero masses are
allowed. Both marginals are fixed by the uncentered edge table.
-/

open Finset
noncomputable section
namespace Rising.BalancedCap

universe u
variable {A B : Type u} [Fintype A] [Fintype B]

structure Edge (K : ℝ) (p : A → ℝ) (q : B → ℝ) (M : A → B → ℝ) : Prop where
  left : ∑ i, p i = 1
  right : ∑ j, q j = 1
  nonneg : ∀ j, 0 ≤ q j
  table : ∀ i j, 0 ≤ M i j ∧ M i j ≤ K
  row : ∀ i, ∑ j, q j * M i j = 1
  col : ∀ j, ∑ i, p i * M i j = 1

def push (q : B → ℝ) (M : A → B → ℝ) (g : B → ℝ) (i : A) : ℝ :=
  ∑ j, q j * (M i j - 1) * g j

variable {K : ℝ} {p : A → ℝ} {q : B → ℝ} {M : A → B → ℝ}

theorem Edge.center (h : Edge K p q M) (j : B) :
    ∑ i, p i * (M i j - 1) = 0 := by
  simp only [mul_sub, mul_one,sum_sub_distrib,h.col,h.left,sub_self]

theorem Edge.pushed_center (h : Edge K p q M) (g : B → ℝ) :
    ∑ i, p i * push q M g i = 0 := by
  simp only [push,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  calc
    _ = (∑ i, p i * (M i j - 1)) * (q j * g j) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h.center,zero_mul]

theorem Edge.contract (h : Edge K p q M) {g : B → ℝ} {C : ℝ}
    (hz : ∑ j, q j * g j = 0) (hb : ∀ j, |g j| ≤ C) (i : A) :
    |push q M g i| ≤ C * (K-1) := by
  have ha : push q M g i = ∑ j, q j * (M i j - K) * g j := by
    unfold push
    rw [← sub_eq_zero,← sum_sub_distrib]
    calc
      _ = (∑ j, q j * g j) * (K-1) := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hz,zero_mul]
  rw [ha]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, q j * (K - M i j) * C := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (h.nonneg j),
          abs_of_nonpos (sub_nonpos.mpr (h.table i j).2),neg_sub]
      exact mul_le_mul_of_nonneg_left (hb j)
        (mul_nonneg (h.nonneg j) (sub_nonneg.mpr (h.table i j).2))
    _ = C * (K-1) := by
      rw [← sum_mul]
      simp only [mul_sub,sum_sub_distrib,← sum_mul,h.row,h.right]
      ring

/-- A path with one free spin and a fixed far endpoint. The length is one
plus the number of internal vertices. -/
inductive Path (K : ℝ) : {X : Type u} → [Fintype X] → (X → ℝ) → ℕ → (X → ℝ) → Prop
  | last {X Y : Type u} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
      {M : X → Y → ℝ} (e : Edge K p q M) (j : Y) : Path K p 0 (fun i => M i j - 1)
  | step {X Y : Type u} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
      {M : X → Y → ℝ} {g : Y → ℝ} {k : ℕ} (e : Edge K p q M) (path : Path K q k g) :
      Path K p (k+1) (push q M g)

theorem Path.bound {g : A → ℝ} {k : ℕ} (hp : Path K p k g) (hK : K ≤ 2) :
    (∑ i, p i * g i) = 0 ∧ ∀ i, |g i| ≤ (K-1)^k := by
  induction hp with
  | last e j =>
    refine ⟨e.center j, fun i => ?_⟩
    rw [pow_zero,abs_le]
    have ht := e.table i j
    constructor <;> linarith
  | step e _ ih =>
    refine ⟨e.pushed_center _, fun i => ?_⟩
    rw [pow_succ]
    exact e.contract ih.1 ih.2 i

/-- Closing a centered path with at least two internal vertices.
Each far endpoint indexes its own centered path function. -/
theorem cycle_lower (h1 : 1 ≤ K) (h2 : K ≤ 2)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {k : ℕ} (hk : 2 ≤ k) {F : A → A → ℝ} (hF : ∀ i, Path K p k (F i)) :
    K * (2 - K) ≤ 1 + ∑ i, p i * F i i := by
  have hpow : (K - 1)^k ≤ (K - 1)^2 :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hk
  have h : ∑ i, p i * (-((K-1)^2)) ≤ ∑ i, p i * F i i := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    exact (abs_le.mp (((hF i).bound h2).2 i |>.trans hpow)).1
  rw [← sum_mul,hs] at h
  linarith

/-- Equality in the one-step coefficient on a two-symbol alphabet. -/
def binary (K : ℝ) (i j : Bool) := if i = j then 2-K else K

theorem binary_edge (h1 : 1 ≤ K) (h2 : K ≤ 2) :
    Edge K (fun _ => 1/2) (fun _ => 1/2) (binary K) := by
  constructor
  · simp
  · simp
  · intro; norm_num
  · intro i j
    unfold binary
    split <;> constructor <;> linarith
  · intro i
    cases i <;> simp [binary] <;> ring
  · intro j
    cases j <;> simp [binary] <;> ring

theorem binary_attains (K : ℝ) :
    push (fun _ => 1/2) (binary K) (fun i => if i then 1 else -1) true = -(K-1) := by
  simp [push, binary]
  ring

/-- At the endpoint a single triangle can already have weight zero. -/
theorem triangle_zero :
    (∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
      (1/2 : ℝ)^3 * binary 2 x y * binary 2 y z * binary 2 z x) = 0 := by
  simp [binary]

/-- For every radius bound above one a positive rational Ising parameter
gives a balanced table below the cap two in the hard regime of Theorem H′.
This verifies the parameters, not the complexity reduction. -/
theorem choose_ising {D : ℝ} (hD : 1 < D) :
    ∃ b : ℚ, 0 < (b : ℝ) ∧ (b : ℝ) < 1 ∧
       D * (1 - (b : ℝ)) > 1 + (b : ℝ) ∧
       1 < 2 / (1 + (b : ℝ)) ∧ 2 / (1 + (b : ℝ)) < 2 ∧
       2 - 2 / (1 + (b : ℝ)) = 2 / (1 + (b : ℝ)) * (b : ℝ) := by
  have hd : 0 < D + 1 := by linarith
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn
    (show (0 : ℝ) < (D-1)/(D+1) from div_pos (by linarith) hd)
  have hlt : (b : ℝ) < 1 := hb'.trans ((div_lt_one hd).mpr (by linarith))
  have hb1 : 0 < 1 + (b : ℝ) := by linarith
  refine ⟨b,hb,hlt,?_,(lt_div_iff₀ hb1).mpr ?_,(div_lt_iff₀ hb1).mpr ?_,?_⟩
  · linarith [(lt_div_iff₀ hd).mp hb']
  · linarith
  · linarith
  · field_simp
    ring

end Rising.BalancedCap


