import ColoringFiveQuarters.Defs

/-! # A polynomial bound on the number of sweeps -/

namespace Endpoint.Sweep

variable {n q N : ℕ} {β σ Z : ℝ}

/-- An explicit bound on the number of contraction rounds before the final
singleton sweep, including the case of zero islands. -/
theorem rounds_bound (hβ : 0 < β) (hσ : 0 ≤ σ) (hN : N ≤ n)
    (hq : 1 ≤ q) (hqn : q ≤ 2 * n) (hZ : Z = N * (1 + σ * (1 + 2 * q))) :
    (⌈8 * β⁻¹ * Z * (n : ℝ) * Real.log (2 * (q : ℝ))⌉₊ : ℝ) ≤
      (32 * β⁻¹ * (1 + 4 * σ) + 1) * ((n : ℝ) + 1)^4 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₂ : (q : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hqn
  have hN' : (N : ℝ) ≤ (n : ℝ) + 1 :=
    (Nat.cast_le.mpr hN).trans (by linarith)
  have hZ₀ : 0 ≤ Z := by rw [hZ]; positivity
  have hZ' : Z ≤ ((n : ℝ) + 1) * ((1 + 4 * σ) * ((n : ℝ) + 1)) := by
    rw [hZ]
    refine mul_le_mul hN' ?_ (by positivity) (by positivity)
    linear_combination hn + 3 * hσ + 2 * σ * hq₂
  have hl : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hu : Real.log (2 * (q : ℝ)) ≤ 4 * ((n : ℝ) + 1) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * (q : ℝ))]
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  calc
    _ ≤ 8 * β⁻¹ * (((n : ℝ) + 1) * ((1 + 4 * σ) * ((n : ℝ) + 1))) *
        ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)) + ((n : ℝ) + 1)^4 := by
      refine add_le_add ?_ (one_le_pow₀ (by linarith))
      have hn' : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      gcongr
    _ = _ := by ring

/-- The total number of singleton sweeps includes one final sweep. -/
theorem rounds_succ_bound (hβ : 0 < β) (hσ : 0 ≤ σ) (hN : N ≤ n)
    (hq : 1 ≤ q) (hqn : q ≤ 2 * n) (hZ : Z = N * (1 + σ * (1 + 2 * q))) :
    ((⌈8 * β⁻¹ * Z * (n : ℝ) * Real.log (2 * (q : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤
      (32 * β⁻¹ * (1 + 4 * σ) + 2) * ((n : ℝ) + 1)^4 := by
  rw [Nat.cast_add, Nat.cast_one]
  have h := one_le_pow₀ (show 1 ≤ (n : ℝ) + 1 by simp) (n := 4)
  linear_combination rounds_bound hβ hσ hN hq hqn hZ + h

end Endpoint.Sweep
