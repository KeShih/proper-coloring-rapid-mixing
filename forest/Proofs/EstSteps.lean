import Proofs.EstTape2

/-!
# Est: the tape-length bound (target (4), stage 3)

Assembling `Proofs/EstTape.lean` and `Proofs/EstTape2.lean` into

`tapeLength ≤ tapeConst · N⁹ · η⁻⁴ · log(N/η)³ · (1 + log(1/δ))`,

that is, `CountInput.sharpLimit tapeConst`.  The exponents are exactly those of
the target: `L` contributes `N·log`, `J` contributes `N·η⁻²`,
`stepsPerSample` contributes `N⁷·η⁻²·log`, the color radius one more `log`,
and the batch count the factor `1 + log(1/δ)`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable (s : Estimator.Setup)

/-! ### The inverse temperature `ψ` of the per-batch cap. -/

theorem two_div_psi_eq : (2 / s.ψ : ℚ) = 48 * (s.L : ℚ) * (s.J : ℚ) := by
  unfold Estimator.Setup.ψ
  rw [div_eq_mul_inv, one_div, inv_inv]
  ring

theorem one_le_two_div_psi (hh : 1 ≤ s.h) (hQ : 1 ≤ s.g.Q) (hη0 : 0 < s.η) :
    (1 : ℝ) ≤ ((2 / s.ψ : ℚ) : ℝ) := by
  have hL : (1 : ℝ) ≤ (s.L : ℝ) := by exact_mod_cast one_le_L s hh hQ hη0
  have hJ : (1 : ℝ) ≤ (s.J : ℝ) := by exact_mod_cast one_le_J s hh hη0
  rw [two_div_psi_eq s]
  push_cast
  nlinarith

/-- `2/ψ = 48·L·J ≤ 3221225472 (N/η)^8`. -/
theorem two_div_psi_le (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    ((2 / s.ψ : ℚ) : ℝ) ≤ 3221225472 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 8 := by
  have hLp := L_poly s hη0 hη1
  have hJp := J_poly s hη0 hη1
  have hJ0 : (0 : ℝ) ≤ (s.J : ℝ) := Nat.cast_nonneg _
  rw [two_div_psi_eq s]
  push_cast
  calc 48 * (s.L : ℝ) * (s.J : ℝ) = 48 * ((s.L : ℝ) * (s.J : ℝ)) := by ring
    _ ≤ 48 * ((16384 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 6)
          * (4096 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 2)) := by
        have h := mul_le_mul hLp hJp hJ0 (by positivity)
        linarith
    _ = 3221225472 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 8 := by ring

theorem cLog_two_div_psi_le (hh : 1 ≤ s.h) (hQ : 1 ≤ s.g.Q)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    ((Estimator.cLog (2 / s.ψ) : ℕ) : ℝ)
      ≤ 41 / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) :=
  cLog_num_bound s _ 3221225472 41 32 8 (by norm_num) (by norm_num) (by norm_num)
    (one_le_two_div_psi s hh hQ hη0) hη0 hη1 (two_div_psi_le s hη0 hη1)

/-! ### The inner mixing-time logarithm. -/

theorem one_le_Q1_div_bw (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (1 : ℝ) ≤ ((((s.g.Q : ℚ) + 1) / s.blankWeight : ℚ) : ℝ) := by
  have hbw := blankWeight_pos_real s hη0
  have hbw1 := blankWeight_le_one s hη0 hη1
  have hQ0 : (0 : ℝ) ≤ (s.g.Q : ℝ) := Nat.cast_nonneg _
  push_cast
  rw [le_div_iff₀ hbw]
  linarith

theorem Q1_div_bw_le (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    ((((s.g.Q : ℚ) + 1) / s.blankWeight : ℚ) : ℝ)
      ≤ 4096 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 5 := by
  have hbw := blankWeight_pos_real s hη0
  have hinv := inv_blankWeight_le s hη0
  have hQ1 := Q1_le_N s
  have hN0 := N_pos s
  have h2 : (s.g.N : ℝ) ^ 5 / (s.η : ℝ) ^ 2 ≤ ((s.g.N : ℝ) / (s.η : ℝ)) ^ 5 :=
    pow_div_le_M_pow s 5 2 (by norm_num) hη0 hη1
  push_cast
  calc ((s.g.Q : ℝ) + 1) / (s.blankWeight : ℝ)
      = ((s.g.Q : ℝ) + 1) * (1 / (s.blankWeight : ℝ)) := by ring
    _ ≤ (s.g.N : ℝ) * (4096 * (s.g.N : ℝ) ^ 4 / (s.η : ℝ) ^ 2) :=
        mul_le_mul hQ1 hinv (one_div_nonneg.mpr hbw.le) hN0.le
    _ = 4096 * ((s.g.N : ℝ) ^ 5 / (s.η : ℝ) ^ 2) := by ring
    _ ≤ 4096 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 5 := by linarith

theorem cLog_Q1_div_bw_le (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    ((Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℕ) : ℝ)
      ≤ 18 / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) :=
  cLog_num_bound s _ 4096 18 12 5 (by norm_num) (by norm_num) (by norm_num)
    (one_le_Q1_div_bw s hη0 hη1) hη0 hη1 (Q1_div_bw_le s hη0 hη1)

/-! ### The number of steps per sample. -/

/-- The bracket of `stepsPerSample` is `O(N log(N/η))`. -/
theorem bracket_le (hh : 1 ≤ s.h) (hQ : 1 ≤ s.g.Q) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.h : ℝ) * ((Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℕ) : ℝ)
        + 2 * ((Estimator.cLog (2 / s.ψ) : ℕ) : ℝ)
      ≤ 100 * (Real.log 2)⁻¹ * (s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := le_of_lt (L_pos s hη0 hη1)
  have hc1 := cLog_Q1_div_bw_le s hη0 hη1
  have hc2 := cLog_two_div_psi_le s hh hQ hη0 hη1
  have hb1 : (s.h : ℝ) * ((Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℕ) : ℝ)
      ≤ 18 * (Real.log 2)⁻¹ * ((s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ))) :=
    le_of_le_of_eq (mul_le_mul (h_le_N s) hc1 (Nat.cast_nonneg _) (le_of_lt (N_pos s)))
      (by ring)
  have hc2' : ((Estimator.cLog (2 / s.ψ) : ℕ) : ℝ)
      ≤ 41 * (Real.log 2)⁻¹ * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) :=
    le_of_le_of_eq hc2 (by ring)
  have hb3 : Real.log ((s.g.N : ℝ) / (s.η : ℝ))
      ≤ (s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
    nlinarith [one_le_N s, hL0]
  have hb4 : 82 * (Real.log 2)⁻¹ * Real.log ((s.g.N : ℝ) / (s.η : ℝ))
      ≤ 82 * (Real.log 2)⁻¹ * ((s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ))) :=
    mul_le_mul_of_nonneg_left hb3 (mul_nonneg (by norm_num) (inv_nonneg.mpr hlog2.le))
  linarith

/-- `stepsPerSample ≤ ⌈·⌉ ≤ argument + 1`. -/
theorem stepsPerSample_le_arg (hη0 : 0 < s.η) :
    (s.stepsPerSample : ℝ)
      ≤ 2 * (4 : ℝ) ^ s.r / (s.blankWeight : ℝ)
          * ((s.h : ℝ) * ((Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℕ) : ℝ)
            + 2 * ((Estimator.cLog (2 / s.ψ) : ℕ) : ℝ)) + 1 := by
  have hbw : (0 : ℚ) < s.blankWeight := blankWeight_pos s hη0
  have harg : (0 : ℚ) ≤ 2 * (4 : ℚ) ^ s.r / s.blankWeight
      * ((s.h : ℚ) * ((Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℕ) : ℚ)
        + 2 * ((Estimator.cLog (2 / s.ψ) : ℕ) : ℚ)) := by
    refine mul_nonneg (div_nonneg (by positivity) hbw.le) ?_
    positivity
  have hceil := Nat.ceil_lt_add_one harg
  have hcast : (s.stepsPerSample : ℝ)
      < ((2 * (4 : ℚ) ^ s.r / s.blankWeight
          * ((s.h : ℚ) * ((Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℕ) : ℚ)
            + 2 * ((Estimator.cLog (2 / s.ψ) : ℕ) : ℚ)) : ℚ) : ℝ) + 1 := by
    unfold Estimator.Setup.stepsPerSample
    exact_mod_cast hceil
  push_cast at hcast
  linarith

/-- `stepsPerSample ≤ 13107201 (log 2)⁻¹ · N⁷ η⁻² log(N/η)`. -/
theorem stepsPerSample_le (hh : 1 ≤ s.h) (hQ : 1 ≤ s.g.Q)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.stepsPerSample : ℝ)
      ≤ 13107201 * (Real.log 2)⁻¹ * (s.g.N : ℝ) ^ 7 * ((s.η : ℝ)⁻¹) ^ 2
          * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbw := blankWeight_pos_real s hη0
  have hL0 : 0 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := le_of_lt (L_pos s hη0 hη1)
  -- the prefactor
  have hA : 2 * (4 : ℝ) ^ s.r / (s.blankWeight : ℝ)
      ≤ 131072 * (s.g.N : ℝ) ^ 6 / (s.η : ℝ) ^ 2 := by
    have h1 := four_pow_r_le s hQ
    have h2 := inv_blankWeight_le s hη0
    have he : 2 * (4 : ℝ) ^ s.r / (s.blankWeight : ℝ)
        = (2 * (4 : ℝ) ^ s.r) * (1 / (s.blankWeight : ℝ)) := by ring
    rw [he]
    calc (2 * (4 : ℝ) ^ s.r) * (1 / (s.blankWeight : ℝ))
        ≤ (2 * (16 * (s.g.N : ℝ) ^ 2)) * (4096 * (s.g.N : ℝ) ^ 4 / (s.η : ℝ) ^ 2) :=
          mul_le_mul (by linarith) h2 (one_div_nonneg.mpr hbw.le) (by positivity)
      _ = 131072 * (s.g.N : ℝ) ^ 6 / (s.η : ℝ) ^ 2 := by ring
  -- the bracket
  have hB := bracket_le s hh hQ hη0 hη1
  have hbr0 : (0 : ℝ) ≤ (s.h : ℝ)
      * ((Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℕ) : ℝ)
      + 2 * ((Estimator.cLog (2 / s.ψ) : ℕ) : ℝ) := by positivity
  have hX : 2 * (4 : ℝ) ^ s.r / (s.blankWeight : ℝ)
        * ((s.h : ℝ) * ((Estimator.cLog (((s.g.Q : ℚ) + 1) / s.blankWeight) : ℕ) : ℝ)
          + 2 * ((Estimator.cLog (2 / s.ψ) : ℕ) : ℝ))
      ≤ (131072 * (s.g.N : ℝ) ^ 6 / (s.η : ℝ) ^ 2)
          * (100 * (Real.log 2)⁻¹ * (s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ))) :=
    mul_le_mul hA hB hbr0 (by positivity)
  have heq : (131072 * (s.g.N : ℝ) ^ 6 / (s.η : ℝ) ^ 2)
      * (100 * (Real.log 2)⁻¹ * (s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)))
      = 13107200 * (Real.log 2)⁻¹ * (s.g.N : ℝ) ^ 7 * ((s.η : ℝ)⁻¹) ^ 2
          * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by ring
  -- the rounding term
  have h1 : (1 : ℝ) ≤ (s.g.N : ℝ) ^ 7 := one_le_pow₀ (one_le_N s)
  have h2 : (1 : ℝ) ≤ 1 / (s.η : ℝ) ^ 2 := one_le_inv_eta_sq s hη0 hη1
  have h3 : (1 : ℝ) ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) / Real.log 2 :=
    (one_le_div hlog2).mpr (log2_le_L s hη0 hη1)
  have hm1 : (1 : ℝ) ≤ (s.g.N : ℝ) ^ 7 * (1 / (s.η : ℝ) ^ 2) := by nlinarith
  have hm2 : (1 : ℝ) ≤ (s.g.N : ℝ) ^ 7 * (1 / (s.η : ℝ) ^ 2)
      * (Real.log ((s.g.N : ℝ) / (s.η : ℝ)) / Real.log 2) := by nlinarith
  have hone : (1 : ℝ) ≤ (Real.log 2)⁻¹ * (s.g.N : ℝ) ^ 7 * ((s.η : ℝ)⁻¹) ^ 2
      * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
    calc (1 : ℝ) ≤ (s.g.N : ℝ) ^ 7 * (1 / (s.η : ℝ) ^ 2)
          * (Real.log ((s.g.N : ℝ) / (s.η : ℝ)) / Real.log 2) := hm2
      _ = (Real.log 2)⁻¹ * (s.g.N : ℝ) ^ 7 * ((s.η : ℝ)⁻¹) ^ 2
          * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by ring
  have hceil := stepsPerSample_le_arg s hη0
  rw [heq] at hX
  linarith

/-! ### The cap and the tape length. -/

/-- The absolute constant of the per-batch cap. -/
def capConst : ℝ :=
  12 * (19 / Real.log 2) * 2049 * (13107201 / Real.log 2) * (15 / Real.log 2)

/-- The absolute constant of the tape-length bound. -/
def tapeConst : ℝ := (8 / Real.log 2 + 9) * capConst

theorem capConst_pos : 0 < capConst := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold capConst
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
    (div_pos (by norm_num) hlog2)) (by norm_num)) (div_pos (by norm_num) hlog2))
    (div_pos (by norm_num) hlog2)

theorem tapeConst_pos : 0 < tapeConst := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold tapeConst
  exact mul_pos (by linarith [div_pos (show (0:ℝ) < 8 by norm_num) hlog2]) capConst_pos

/-- `cap ≤ capConst · N⁹ η⁻⁴ log(N/η)³`. -/
theorem cap_le (hh : 1 ≤ s.h) (hQ : 1 ≤ s.g.Q) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.cap : ℝ) ≤ capConst * (s.g.N : ℝ) ^ 9 / (s.η : ℝ) ^ 4
      * (Real.log ((s.g.N : ℝ) / (s.η : ℝ))) ^ 3 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := le_of_lt (L_pos s hη0 hη1)
  have hN0 : (0 : ℝ) ≤ (s.g.N : ℝ) := le_of_lt (N_pos s)
  have hinv2 : (0 : ℝ) ≤ 1 / Real.log 2 := div_nonneg (by norm_num) hlog2.le
  have hcast : (s.cap : ℝ)
      = (12 * (s.L : ℝ)) * (s.J : ℝ) * (s.stepsPerSample : ℝ) * (9 + 2 * (s.r : ℝ)) := by
    unfold Estimator.Setup.cap; push_cast; ring
  have hb1 : (0 : ℝ) ≤ 12 * (19 / Real.log 2 * (s.g.N : ℝ)
      * Real.log ((s.g.N : ℝ) / (s.η : ℝ))) := by
    refine mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ?_ hN0) hL0)
    exact div_nonneg (by norm_num) hlog2.le
  have hb2 : (0 : ℝ) ≤ 2049 * (s.g.N : ℝ) / (s.η : ℝ) ^ 2 := by positivity
  have hb3 : (0 : ℝ) ≤ 13107201 * (Real.log 2)⁻¹ * (s.g.N : ℝ) ^ 7 * ((s.η : ℝ)⁻¹) ^ 2
      * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ?_)
      (by positivity)) (by positivity)) hL0
    exact inv_nonneg.mpr hlog2.le
  rw [hcast]
  calc (12 * (s.L : ℝ)) * (s.J : ℝ) * (s.stepsPerSample : ℝ) * (9 + 2 * (s.r : ℝ))
      ≤ (12 * (19 / Real.log 2 * (s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ))))
          * (2049 * (s.g.N : ℝ) / (s.η : ℝ) ^ 2)
          * (13107201 * (Real.log 2)⁻¹ * (s.g.N : ℝ) ^ 7 * ((s.η : ℝ)⁻¹) ^ 2
              * Real.log ((s.g.N : ℝ) / (s.η : ℝ)))
          * (15 / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ))) :=
        mul_le_mul4 (by linarith [L_le s hη0 hη1]) (J_bound s hη0 hη1)
          (stepsPerSample_le s hh hQ hη0 hη1) (nine_two_r_bound s hη0 hη1 hQ)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hb1 hb2 hb3
    _ = capConst * (s.g.N : ℝ) ^ 9 / (s.η : ℝ) ^ 4
          * (Real.log ((s.g.N : ℝ) / (s.η : ℝ))) ^ 3 := by
        unfold capConst; ring

/-- **Target (4) of Proposition 11.4.**  The tape length obeys the explicit
`sharpLimit` bound with the absolute constant `tapeConst`. -/
theorem tapeLength_sharpLimit (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1) :
    CountInput.sharpLimit tapeConst s.g s.η s.δ s.tapeLength := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := le_of_lt (L_pos s hη0 hη1)
  have hδ0R : (0 : ℝ) < (s.δ : ℝ) := by exact_mod_cast hδ0
  have hδ1R : (s.δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hlogδ : 0 ≤ Real.log (1 / (s.δ : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0R]; linarith)
  have hη0R := eta_pos_real s hη0
  unfold CountInput.sharpLimit
  by_cases hz : s.zeroCase ∨ s.h * s.g.Q = 0
  · have h0 : s.tapeLength = 0 := by
      unfold Estimator.Setup.tapeLength; rw [if_pos hz]
    rw [h0]
    have hrhs : (0 : ℝ) ≤ tapeConst * (s.g.N : ℝ) ^ 9 * ((s.η : ℝ)⁻¹) ^ 4
        * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) ^ 3 * (1 + Real.log (1 / (s.δ : ℝ))) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt tapeConst_pos)
        (by positivity)) (by positivity)) (pow_nonneg hL0 3)) (by linarith)
    simpa using hrhs
  · have hhQ : s.h * s.g.Q ≠ 0 := (not_or.mp hz).2
    have hh : 1 ≤ s.h := Nat.pos_of_ne_zero (fun h => hhQ (by simp [h]))
    have hQ : 1 ≤ s.g.Q := Nat.pos_of_ne_zero (fun h => hhQ (by simp [h]))
    have htl : (s.tapeLength : ℝ) = (2 * (s.halfBatches : ℝ) + 1) * (s.cap : ℝ) := by
      unfold Estimator.Setup.tapeLength
      rw [if_neg hz]
      push_cast; ring
    have hcoef0 : (0 : ℝ) ≤ (8 / Real.log 2 + 9) * (1 + Real.log (1 / (s.δ : ℝ))) :=
      mul_nonneg (by linarith [div_nonneg (show (0:ℝ) ≤ 8 by norm_num) hlog2.le])
        (by linarith)
    calc (s.tapeLength : ℝ) = (2 * (s.halfBatches : ℝ) + 1) * (s.cap : ℝ) := htl
      _ ≤ ((8 / Real.log 2 + 9) * (1 + Real.log (1 / (s.δ : ℝ))))
            * (capConst * (s.g.N : ℝ) ^ 9 / (s.η : ℝ) ^ 4
                * (Real.log ((s.g.N : ℝ) / (s.η : ℝ))) ^ 3) :=
          mul_le_mul (halfBatches_bound s hδ0 hδ1) (cap_le s hh hQ hη0 hη1)
            (Nat.cast_nonneg _) hcoef0
      _ = tapeConst * (s.g.N : ℝ) ^ 9 * ((s.η : ℝ)⁻¹) ^ 4
            * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) ^ 3 * (1 + Real.log (1 / (s.δ : ℝ))) := by
          unfold tapeConst; ring

end Forest.Est
