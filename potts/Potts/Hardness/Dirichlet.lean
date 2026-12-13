import Mathlib

/-!
# Simultaneous Dirichlet approximation

CUT.md, "Histogram and Boolean labels": "pigeonholing multiples modulo one gives
arbitrarily small errors". For a real vector `ρ`, a tolerance `ε > 0` and a positive
integer `z₀`, some multiple `z` of `z₀` makes `z ρ` lie within `ε` of an integer vector.
Pigeonhole the fractional parts of `j z₀ ρ` (`0 ≤ j ≤ M^|ι|`) into the `M^|ι|` boxes of
side `1/M ≤ ε`.
-/

open Finset

namespace Potts.Hardness

/-- Two nonnegative reals whose `M`-scaled natural floors agree are within `1/M`. -/
theorem abs_sub_lt_of_floor_mul_eq {M : ℕ} (hM : 0 < M) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : ⌊(M : ℝ) * x⌋₊ = ⌊(M : ℝ) * y⌋₊) : |x - y| < 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := Nat.floor_le (mul_nonneg hM'.le hx)
  have h2 := Nat.lt_floor_add_one ((M : ℝ) * x)
  have h3 := Nat.floor_le (mul_nonneg hM'.le hy)
  have h4 := Nat.lt_floor_add_one ((M : ℝ) * y)
  rw [h] at h1 h2
  rw [abs_sub_lt_iff, lt_div_iff₀ hM', lt_div_iff₀ hM']
  constructor <;> nlinarith

/-- The pigeonhole step: two multiples `j z₀ < j' z₀` whose fractional parts fall into
the same boxes give the approximation. -/
theorem approx_of_box_eq {ι : Type*} (ρ : ι → ℝ) {M : ℕ} (hM : 0 < M) (z₀ : ℕ)
    (j j' : ℕ) (hjj : j < j')
    (hbox : ∀ i, ⌊(M : ℝ) * Int.fract ((j' : ℝ) * z₀ * ρ i)⌋₊ =
      ⌊(M : ℝ) * Int.fract ((j : ℝ) * z₀ * ρ i)⌋₊) :
    ∃ z : ℕ, z₀ ≤ z ∧ ∃ h : ι → ℤ, ∀ i, |(z : ℝ) * ρ i - h i| < 1 / M := by
  refine ⟨(j' - j) * z₀, ?_, fun i => ⌊(j' : ℝ) * z₀ * ρ i⌋ - ⌊(j : ℝ) * z₀ * ρ i⌋, ?_⟩
  · exact Nat.le_mul_of_pos_left z₀ (Nat.sub_pos_of_lt hjj)
  · intro i
    have hcast : (((j' - j) * z₀ : ℕ) : ℝ) = ((j' : ℝ) - j) * z₀ := by
      rw [Nat.cast_mul, Nat.cast_sub hjj.le]
    have heq : (((j' - j) * z₀ : ℕ) : ℝ) * ρ i -
        ((⌊(j' : ℝ) * z₀ * ρ i⌋ - ⌊(j : ℝ) * z₀ * ρ i⌋ : ℤ) : ℝ) =
        Int.fract ((j' : ℝ) * z₀ * ρ i) - Int.fract ((j : ℝ) * z₀ * ρ i) := by
      rw [hcast, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    rw [heq]
    exact abs_sub_lt_of_floor_mul_eq hM (Int.fract_nonneg _) (Int.fract_nonneg _) (hbox i)

theorem simultaneous_approx {ι : Type*} [Fintype ι] (ρ : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (z₀ : ℕ) (hz₀ : 0 < z₀) :
    ∃ z : ℕ, z₀ ≤ z ∧ ∃ h : ι → ℤ, ∀ i, |(z : ℝ) * ρ i - h i| ≤ ε := by
  classical
  set M : ℕ := ⌈1 / ε⌉₊ + 1 with hMdef
  have hM : 0 < M := Nat.succ_pos _
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMε : 1 / (M : ℝ) < ε := by
    rw [one_div_lt hM' hε]
    have h1 := Nat.le_ceil (1 / ε)
    have h2 : (M : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by simp [hMdef]
    linarith
  have hlt : ∀ (j : ℕ) (i : ι),
      ⌊(M : ℝ) * Int.fract ((j : ℝ) * z₀ * ρ i)⌋₊ < M := by
    intro j i
    rw [Nat.floor_lt (mul_nonneg hM'.le (Int.fract_nonneg _))]
    have := Int.fract_lt_one ((j : ℝ) * z₀ * ρ i)
    nlinarith
  let box : Fin (M ^ Fintype.card ι + 1) → (ι → Fin M) := fun j i =>
    ⟨⌊(M : ℝ) * Int.fract (((j : ℕ) : ℝ) * z₀ * ρ i)⌋₊, hlt j i⟩
  have hcard : Fintype.card (ι → Fin M) < Fintype.card (Fin (M ^ Fintype.card ι + 1)) := by
    simp
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hfl : ∀ i, ⌊(M : ℝ) * Int.fract (((a : ℕ) : ℝ) * z₀ * ρ i)⌋₊ =
      ⌊(M : ℝ) * Int.fract (((b : ℕ) : ℝ) * z₀ * ρ i)⌋₊ := by
    intro i
    have := congrArg Fin.val (congrFun heq i)
    simpa [box] using this
  have hne : (a : ℕ) ≠ b := Fin.val_injective.ne hab
  have key : ∃ z : ℕ, z₀ ≤ z ∧ ∃ h : ι → ℤ, ∀ i, |(z : ℝ) * ρ i - h i| < 1 / M := by
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    · exact approx_of_box_eq ρ hM z₀ a b hlt' (fun i => (hfl i).symm)
    · exact approx_of_box_eq ρ hM z₀ b a hlt' hfl
  obtain ⟨z, hz, h, hh⟩ := key
  exact ⟨z, hz, h, fun i => (hh i).le.trans hMε.le⟩

end Potts.Hardness
