import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Uniform schedules for the reveal and the true pins -/

noncomputable section
namespace Endpoint

/-- All constants are chosen before the graph or accuracy parameters. -/
structure ScheduleParams (a ζ : ℝ) where
  c : ℝ
  τ : ℝ
  p : ℝ
  decay : ℝ
  k₀ : ℕ
  q₀ : ℕ
  a_pos : 0 < a
  zeta_pos : 0 < ζ
  c_pos : 0 < c
  c_le : Real.exp c ≤ 3 / 2
  tau_pos : 0 < τ
  half : 2 * τ ≤ 1
  short : τ ≤ Real.exp (-2 / a)
  slow : τ * (8 * (1 + 14 / a)) ≤ c
  p_pos : 0 < p
  gain : 32 * p ≤ (1 - Real.exp (-1)) * τ * ζ
  decay_pos : 0 < decay
  decay_le : decay ≤ 1
  decay_cost : decay ≤ c * ζ / 4
  decay_pin : decay ≤ p
  start : 2 ≤ p * ((k₀ : ℝ) + 1)
  palette : 1 ≤ a * q₀
  rounding : 2 ≤ τ * ζ * q₀

namespace ScheduleParams

variable {a ζ : ℝ}

def choose (ha : 0 < a) (hζ : 0 < ζ) : ScheduleParams a ζ := by
  let c := Real.log (3 / 2)
  have hc : 0 < c := Real.log_pos (by norm_num)
  let τ := min (1 / 2 : ℝ) (min (Real.exp (-2 / a)) (c / (8 * (1 + 14 / a))))
  have hτ : 0 < τ := by unfold τ; positivity
  let p := (1 - Real.exp (-1)) * τ * ζ / 32
  have h₁ : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hp : 0 < p := by unfold p; positivity
  let δ := min 1 (min (c * ζ / 4) p)
  let q₀ := max ⌈1 / a⌉₊ ⌈2 / (τ * ζ)⌉₊
  refine ⟨c, τ, p, δ, ⌈2 / p⌉₊, q₀, ha, hζ, hc, ?_, hτ, ?_, ?_, ?_, hp, ?_, ?_,
    min_le_left .., (min_le_right ..).trans (min_le_left ..),
    (min_le_right ..).trans (min_le_right ..), ?_, ?_, ?_⟩
  · exact le_of_eq (Real.exp_log (by norm_num))
  · linarith only [show τ ≤ 1 / 2 from min_le_left ..]
  · exact (min_le_right ..).trans (min_le_left ..)
  · exact (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  · unfold p
    exact le_of_eq (by ring)
  · unfold δ
    positivity
  · exact (div_le_iff₀' hp).mp ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  · exact (div_le_iff₀' ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left ..)))
  · exact (div_le_iff₀' (mul_pos hτ hζ)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))

variable (s : ScheduleParams a ζ)

/-- No report is needed if the candidate set is too small. -/
def steps (q m : ℕ) : ℕ := if (m : ℝ) < ζ * q then 0 else ⌊s.τ * m⌋₊

theorem steps_le (q m : ℕ) : (s.steps q m : ℝ) ≤ s.τ * m := by
  have hτ := s.tau_pos
  unfold steps
  split
  · simp only [Nat.cast_zero]
    positivity
  · exact Nat.floor_le (by positivity)

theorem steps_lower {q m : ℕ} (hq : s.q₀ ≤ q) (hm : ζ * q ≤ (m : ℝ)) :
    s.τ * m ≤ 2 * (s.steps q m : ℝ) := by
  have hτ := s.tau_pos
  have hz := s.zeta_pos
  have hround : 2 ≤ s.τ * m := calc
    2 ≤ s.τ * ζ * s.q₀ := s.rounding
    _ ≤ s.τ * ζ * q := mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by positivity)
    _ ≤ s.τ * m := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm hτ.le
  rw [steps, if_neg (not_lt.mpr hm)]
  linarith only [Nat.lt_floor_add_one (s.τ * m), hround]

theorem bounds {q : ℕ} (hq : s.q₀ ≤ q) (m : ℕ) :
    1 ≤ a * q ∧
    2 * s.steps q m ≤ m ∧
    (s.steps q m : ℝ) * (8 * (1 + 14 / a)) ≤ s.c * m ∧
    (s.steps q m : ℝ) ≤ Real.exp (-2 / a) * m ∧
    (2 * (s.p * q) ≤ (s.steps q m : ℝ) * ((1 - Real.exp (-1)) * (ζ * q) / (8 * m)) ∨
      s.steps q m = 0 ∧ (m : ℝ) < ζ * q) := by
  have ha := s.a_pos
  have hn := s.steps_le q m
  have hx := Nat.cast_nonneg (α := ℝ) m
  refine ⟨s.palette.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hq) ha.le), ?_,
    ?_, hn.trans (mul_le_mul_of_nonneg_right s.short hx), ?_⟩
  · have h : 2 * (s.steps q m : ℝ) ≤ m := by
      linarith only [hn, mul_le_mul_of_nonneg_right s.half hx]
    exact_mod_cast h
  · refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right s.slow hx
  · rcases lt_or_ge (m : ℝ) (ζ * q) with hm | hm
    · exact .inr ⟨if_pos hm, hm⟩
    have hτ := s.tau_pos
    have hz := s.zeta_pos
    have hqpos : 0 < (q : ℝ) := pos_of_mul_pos_right
      (lt_of_lt_of_le zero_lt_one (s.palette.trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) ha.le))) ha.le
    have hmpos := lt_of_lt_of_le (mul_pos hz hqpos) hm
    have he : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    left
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right s.gain (mul_pos hmpos hqpos).le,
      mul_le_mul_of_nonneg_right (s.steps_lower hq hm) (mul_pos he (mul_pos hz hqpos)).le]

end ScheduleParams
end Endpoint
