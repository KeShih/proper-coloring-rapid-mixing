import Targets.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Pi

/-! The finite score equation in Part V. We work on the support of the
base law. The weights are w(y,x) = ρ(x) m_y(x), without normalization,
and r is the penalty in the paper multiplied by ρ. Null reports are omitted.
No invertibility or strict positivity of the penalty is assumed. -/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Forest.Score

variable {X Y : Type} [Fintype X] [Fintype Y]

structure Reports (X Y : Type) [Fintype X] where
  w : Y → X → ℝ
  nonneg : ∀ y x, 0 ≤ w y x
  nonnull : ∀ y, 0 < ∑ x, w y x
  good : Y → Bool
  base : Y
  good_base : good base = true
  support : ∀ x, 0 < w base x

namespace Reports
variable (R : Reports X Y)

def mass (y : Y) : ℝ := ∑ x, R.w y x
def mean (v : X → ℝ) (y : Y) : ℝ := (∑ x, R.w y x * v x) / R.mass y
def H (v : X → ℝ) (y : Y) (x : X) : ℝ :=
  if R.good y then v x - R.mean v y else 0

omit [Fintype Y] in
theorem centered (v : X → ℝ) (y : Y) : ∑ x, R.w y x * R.H v y x = 0 := by
  by_cases h : R.good y = true
  · simp only [H, h, ↓reduceIte, mul_sub, sum_sub_distrib, ← sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (R.nonnull y).ne').symm
  · simp [H, h]

def operator (r : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := r x * v x + ∑ y, R.w y x * R.H v y x
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, mul_add]
    rw [add_add_add_comm, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    by_cases h : R.good y = true
    · simp only [H, h, ↓reduceIte, mean, Pi.add_apply, mul_add, sum_add_distrib, add_div]
      ring
    · simp [H, h]
  map_smul' a v := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_add, mul_sum, mul_left_comm (r x)]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have hav : R.mean (a • v) y = a * R.mean v y := by
      simp only [mean, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    by_cases h : R.good y = true
    · simp only [H, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hav]
      ring
    · simp [H, h]

theorem energy (r v : X → ℝ) :
    (∑ x, R.operator r v x * v x) =
    (∑ x, r x * v x ^ 2) + ∑ y, ∑ x, R.w y x * (R.H v y x)^2 := by
  simp only [operator, LinearMap.coe_mk, AddHom.coe_mk, add_mul, sum_mul, sum_add_distrib,
    mul_assoc, sq]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have eq : ∀ x, R.w y x * (R.H v y x * v x) =
      R.w y x * (R.H v y x * R.H v y x) + R.w y x * R.H v y x * R.mean v y := by
    intro x
    by_cases h : R.good y = true
    · simp only [H, h, ↓reduceIte]
      ring
    · simp [H, h]
  simp only [eq, sum_add_distrib, ← sum_mul, R.centered, zero_mul, add_zero]

/-- The positive base report detects every nonconstant test. -/
theorem constant (r v : X → ℝ) (hr : ∀ x, 0 ≤ r x)
    (hv : (∑ x, R.operator r v x * v x) = 0) : ∀ x, v x = R.mean v R.base := by
  rw [energy] at hv
  have hw : ∀ y x, 0 ≤ R.w y x * (R.H v y x)^2 :=
    fun y x => mul_nonneg (R.nonneg y x) (sq_nonneg _)
  have hp : 0 ≤ ∑ x, r x * v x ^ 2 := sum_nonneg fun x _ => mul_nonneg (hr x) (sq_nonneg _)
  have hh : ∀ y, 0 ≤ ∑ x, R.w y x * (R.H v y x)^2 :=
    fun y => sum_nonneg fun x _ => hw y x
  have hz : (∑ y, ∑ x, R.w y x * (R.H v y x)^2) = 0 :=
    le_antisymm (by linarith only [hv, hp]) (sum_nonneg fun y _ => hh y)
  have hb := (sum_eq_zero_iff_of_nonneg fun y _ => hh y).mp hz R.base (mem_univ _)
  intro x
  have hx := (sum_eq_zero_iff_of_nonneg fun x _ => hw R.base x).mp hb x (mem_univ _)
  have h := (mul_eq_zero.mp hx).resolve_left (R.support x).ne'
  simpa [H, R.good_base, sub_eq_zero] using h

def rhs (d : Y → ℝ) (x : X) : ℝ := ∑ y, R.w y x * d y

/-- A separating linear functional would yield a zero-energy test.
Its constancy contradicts centering of the target scores. -/
theorem solve (r : X → ℝ) (hr : ∀ x, 0 ≤ r x)
    (d : Y → ℝ) (hd : (∑ y, R.mass y * d y) = 0) :
    ∃ v, R.operator r v = R.rhs d := by
  change R.rhs d ∈ LinearMap.range (R.operator r)
  by_contra h
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem h
  let v := fun x : X => f fun i => if x = i then 1 else 0
  have rep (u : X → ℝ) : f u = ∑ x, u x * v x := LinearMap.pi_apply_eq_sum_univ f u
  have hv : f (R.operator r v) = 0 := hker (LinearMap.mem_range_self _ _)
  rw [rep] at hv
  have hc := R.constant r v hr hv
  have hb : (∑ x, R.rhs d x) = 0 := by
    unfold rhs
    rw [sum_comm]
    simpa only [← sum_mul, mass] using hd
  apply hf
  rw [rep]
  simp only [hc, ← sum_mul, hb, zero_mul]

def average (g : X → ℝ) : ℝ :=
  (∑ y, ∑ x, R.w y x * g x) / ∑ y, R.mass y

def diff (g : X → ℝ) (y : Y) : ℝ := R.mean g y - R.average g

omit [Fintype Y] in
theorem mean_mul (g : X → ℝ) (y : Y) : R.mass y * R.mean g y = ∑ x, R.w y x * g x :=
  mul_div_cancel₀ _ (R.nonnull y).ne'

theorem diff_sum (g : X → ℝ) : (∑ y, R.mass y * R.diff g y) = 0 := by
  have hp : 0 < ∑ y, R.mass y :=
    sum_pos (fun y _ => R.nonnull y) ⟨R.base, mem_univ _⟩
  simp only [diff, mul_sub, R.mean_mul, sum_sub_distrib, ← sum_mul]
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ hp.ne').symm

/-- A solution with the score identity. After dividing both sums by the
total weight, the identity is E[g H_Y] = E[d_Y²]. -/
theorem score (r : X → ℝ) (hr : ∀ x, 0 ≤ r x) (g : X → ℝ)
    (hrg : ∀ x, r x * g x = 0) :
    ∃ v : X → ℝ, (∀ x, r x * v x +
      ∑ y, R.w y x * (R.H v y x - R.diff g y) = 0) ∧
      (∑ y, ∑ x, R.w y x * g x * R.H v y x) = ∑ y, R.mass y * (R.diff g y)^2 := by
  obtain ⟨v, hv⟩ := R.solve r hr (R.diff g) (R.diff_sum g)
  have eq (x : X) : r x * v x + (∑ y, R.w y x * R.H v y x) =
      ∑ y, R.w y x * R.diff g y := congrFun hv x
  refine ⟨v, fun x => ?_, ?_⟩
  · simp only [mul_sub, sum_sub_distrib, ← add_sub_assoc, eq, sub_self]
  have test (x : X) : (∑ y, R.w y x * g x * R.H v y x) =
      ∑ y, R.w y x * g x * R.diff g y := by
    simp only [mul_right_comm (R.w _ x) (g x), ← sum_mul, ← eq, add_mul,
      mul_right_comm (r x) (v x), hrg, zero_mul, zero_add]
  rw [sum_comm, sum_congr rfl (fun x _ => test x), sum_comm]
  have step (y : Y) : (∑ x, R.w y x * g x * R.diff g y) =
      R.mass y * (R.diff g y)^2 + R.mass y * R.diff g y * R.average g := by
    rw [← sum_mul, ← R.mean_mul]
    unfold diff
    ring
  simp only [step, sum_add_distrib, ← sum_mul, diff_sum, zero_mul, add_zero]

/-- The pointwise equation in the paper on the support of the base law.
Factors of ρ cancel in the equation. The gain is stated with the same
normalization on both sides. -/
theorem score_equation (ρ : X → ℝ) (hρ : ∀ x, 0 < ρ x)
    (m : Y → X → ℝ) (hw : ∀ y x, R.w y x = ρ x * m y x)
    (r : X → ℝ) (hr : ∀ x, 0 ≤ r x) (g : X → ℝ) (hrg : ∀ x, r x * g x = 0) :
    ∃ v : X → ℝ, (∀ x, r x * v x +
      ∑ y, m y x * (R.H v y x - R.diff g y) = 0) ∧
      (∑ y, ∑ x, R.w y x * g x * R.H v y x) / (∑ y, R.mass y) =
      (∑ y, R.mass y * (R.diff g y)^2) / (∑ y, R.mass y) := by
  obtain ⟨v, he, hG⟩ := R.score (fun x => ρ x * r x)
    (fun x => mul_nonneg (hρ x).le (hr x)) g (fun x => by rw [mul_assoc, hrg, mul_zero])
  refine ⟨v, fun x => ?_, congrArg (· / ∑ y, R.mass y) hG⟩
  apply mul_left_cancel₀ (hρ x).ne'
  rw [mul_zero, mul_add, mul_sum]
  simpa only [hw, mul_assoc] using he x

end Reports
end Forest.Score
