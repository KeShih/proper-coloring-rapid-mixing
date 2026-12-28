import Proofs.EstSize

/-!
# Est: the tape length fits in one fixed polynomial budget (target (1))

`Proofs/EstSteps.lean` bounds the tape length by
`tapeConst · N⁹ η⁻⁴ log(N/η)³ (1+log(1/δ))`; `Proofs/EstSize.lean` bounds `N`
by the length of the instance word.  Here the two are combined into the shape
the target asks for: a single `Budget` — chosen before the instance — with

`tapeLength ≤ B.atSize (|randInput g.word η δ| + ⌈1/η⌉₊ + precision δ)`.

`atSize_mono` lets this budget be merged later with the one needed for the
running time of the program itself.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ### Budgets. -/

/-- A budget with larger data dominates. -/
theorem atSize_mono {B B' : Bit.Budget} (hc : B.coeff ≤ B'.coeff) (hp : B.power ≤ B'.power)
    (k : ℕ) : B.atSize k ≤ B'.atSize k := by
  unfold Bit.Budget.atSize
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hp)

/-- The budget used for the estimator's tape. -/
def tapeBudget : Bit.Budget := ⟨2 ^ 75, 32⟩

/-! ### `log 2 ≥ 1/2`, hence an explicit numeric bound on `tapeConst`. -/

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

theorem inv_log_two_le : (Real.log 2)⁻¹ ≤ 2 := by
  have h := half_le_log_two
  have hpos : (0 : ℝ) < Real.log 2 := by linarith
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

theorem capConst_le : capConst ≤ 2 ^ 50 := by
  have hpos : (0 : ℝ) < Real.log 2 := by linarith [half_le_log_two]
  have hinv := inv_log_two_le
  have e19 : (19 : ℝ) / Real.log 2 = 19 * (Real.log 2)⁻¹ := by ring
  have e13 : (13107201 : ℝ) / Real.log 2 = 13107201 * (Real.log 2)⁻¹ := by ring
  have e15 : (15 : ℝ) / Real.log 2 = 15 * (Real.log 2)⁻¹ := by ring
  have h19 : (19 : ℝ) / Real.log 2 ≤ 38 := by rw [e19]; linarith
  have h13 : (13107201 : ℝ) / Real.log 2 ≤ 26214402 := by rw [e13]; linarith
  have h15 : (15 : ℝ) / Real.log 2 ≤ 30 := by rw [e15]; linarith
  have h19' : (0 : ℝ) ≤ 19 / Real.log 2 := by rw [e19]; positivity
  have h13' : (0 : ℝ) ≤ 13107201 / Real.log 2 := by rw [e13]; positivity
  have h15' : (0 : ℝ) ≤ 15 / Real.log 2 := by rw [e15]; positivity
  unfold capConst
  calc 12 * (19 / Real.log 2) * 2049 * (13107201 / Real.log 2) * (15 / Real.log 2)
      ≤ 12 * 38 * 2049 * 26214402 * 30 := by
        apply mul_le_mul4 (by nlinarith) (le_refl (2049:ℝ)) h13 h15
          (by norm_num) h13' h15' (by norm_num) (by norm_num) (by norm_num)
    _ ≤ 2 ^ 50 := by norm_num

theorem tapeConst_le : tapeConst ≤ 2 ^ 55 := by
  have hpos : (0 : ℝ) < Real.log 2 := by linarith [half_le_log_two]
  have hinv := inv_log_two_le
  have e8 : (8 : ℝ) / Real.log 2 = 8 * (Real.log 2)⁻¹ := by ring
  have h8 : (8 : ℝ) / Real.log 2 + 9 ≤ 25 := by rw [e8]; linarith
  have h8' : (0 : ℝ) ≤ 8 / Real.log 2 + 9 := by rw [e8]; positivity
  unfold tapeConst
  calc (8 / Real.log 2 + 9) * capConst ≤ 25 * 2 ^ 50 :=
        mul_le_mul h8 capConst_le (le_of_lt capConst_pos) (by norm_num)
    _ ≤ 2 ^ 55 := by norm_num

/-! ### The instance word inside the full random input. -/

theorem word_le_randInput (w : Bit.Bits) (ε δ : ℚ) :
    w.length ≤ (randInput w ε δ).length := by
  unfold randInput detInput
  simp only [List.length_append, frame_length]
  omega

/-! ### The tape length against one fixed polynomial budget. -/

/-- **Target (1) of Proposition 11.4.**  One budget, fixed before the instance,
dominates the tape length of every valid instance and every pair of unit
errors. -/
theorem tapeLength_le_budget_of (s : Estimator.Setup) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1) (S : ℕ) (hwS : s.g.word.length ≤ S)
    (hηS : ⌈1 / s.η⌉₊ ≤ S) (hδS : precision s.δ ≤ S) :
    s.tapeLength ≤ tapeBudget.atSize S := by
  set T : ℝ := (S : ℝ) + 2 with hT
  have hη0R := eta_pos_real s hη0
  have hδ0R : (0 : ℝ) < (s.δ : ℝ) := by exact_mod_cast hδ0
  have hδ1R : (s.δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hT2 : (2 : ℝ) ≤ T := by
    have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
    rw [hT]; linarith
  have hT0 : (0 : ℝ) < T := by linarith
  -- the word length is at most the full size
  have hW : (s.g.N : ℝ) ≤ 3 * T ^ 2 := by
    have h1 : s.g.N ≤ 3 * s.g.word.length ^ 2 + 2 := N_le_word s.g
    have h2 : s.g.word.length ≤ S := hwS
    have h3 : s.g.N ≤ 3 * S ^ 2 + 2 := by
      have : s.g.word.length ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left h2 2
      omega
    have h4 : (s.g.N : ℝ) ≤ 3 * (S : ℝ) ^ 2 + 2 := by exact_mod_cast h3
    have h5 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
    rw [hT]; nlinarith
  -- the requested accuracy
  have hEta : (s.η : ℝ)⁻¹ ≤ T := by
    have h1 : ((1 / s.η : ℚ) : ℝ) ≤ ((⌈1 / s.η⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_ceil (1 / s.η : ℚ)
    have h2 : ((⌈1 / s.η⌉₊ : ℕ) : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast hηS
    have h3 : ((1 / s.η : ℚ) : ℝ) = (s.η : ℝ)⁻¹ := by push_cast; ring
    rw [h3] at h1
    rw [hT]; linarith
  -- the requested confidence
  have hDelta : 1 + Real.log (1 / (s.δ : ℝ)) ≤ T := by
    have h1 : Real.log (1 / (s.δ : ℝ)) ≤ ((precision s.δ : ℕ) : ℝ) := by
      unfold precision
      exact Nat.le_ceil _
    have h2 : ((precision s.δ : ℕ) : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast hδS
    rw [hT]; linarith
  -- the logarithm
  have hLog0 : 0 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := le_of_lt (L_pos s hη0 hη1)
  have hLog : Real.log ((s.g.N : ℝ) / (s.η : ℝ)) ≤ 3 * T ^ 3 := by
    have hpos : (0 : ℝ) < (s.g.N : ℝ) / (s.η : ℝ) := div_pos (N_pos s) hη0R
    have h1 : Real.log ((s.g.N : ℝ) / (s.η : ℝ)) ≤ (s.g.N : ℝ) / (s.η : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have h2 : (s.g.N : ℝ) / (s.η : ℝ) ≤ (3 * T ^ 2) * T := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hW hEta (inv_nonneg.mpr hη0R.le) (by positivity)
    linarith [h1, h2]
  -- assemble
  have hmain := tapeLength_sharpLimit s hη0 hη1 hδ0 hδ1
  unfold CountInput.sharpLimit at hmain
  have hN0 : (0 : ℝ) ≤ (s.g.N : ℝ) := le_of_lt (N_pos s)
  have hstep : tapeConst * (s.g.N : ℝ) ^ 9 * ((s.η : ℝ)⁻¹) ^ 4
      * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) ^ 3 * (1 + Real.log (1 / (s.δ : ℝ)))
      ≤ (tapeConst * (3 * T ^ 2) ^ 9) * (T ^ 4) * ((3 * T ^ 3) ^ 3) * T := by
    have hd0 : (0 : ℝ) ≤ 1 + Real.log (1 / (s.δ : ℝ)) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 1 / (s.δ : ℝ) by
        rw [le_div_iff₀ hδ0R]; linarith)
      linarith
    have hTnn : (0 : ℝ) ≤ T := le_of_lt hT0
    exact mul_le_mul4
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 hW 9) (le_of_lt tapeConst_pos))
      (pow_le_pow_left₀ (inv_nonneg.mpr hη0R.le) hEta 4)
      (pow_le_pow_left₀ hLog0 hLog 3) hDelta
      (pow_nonneg (inv_nonneg.mpr hη0R.le) 4) (pow_nonneg hLog0 3) hd0
      (mul_nonneg (le_of_lt tapeConst_pos)
        (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hTnn 2)) 9))
      (pow_nonneg hTnn 4)
      (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg hTnn 3)) 3)
  have hfin : (tapeConst * (3 * T ^ 2) ^ 9) * (T ^ 4) * ((3 * T ^ 3) ^ 3) * T
      ≤ ((2 : ℝ) ^ 75 + 1) * T ^ 32 := by
    have he : (tapeConst * (3 * T ^ 2) ^ 9) * (T ^ 4) * ((3 * T ^ 3) ^ 3) * T
        = (tapeConst * 531441) * T ^ 32 := by ring
    have hc : tapeConst * 531441 ≤ (2 : ℝ) ^ 75 + 1 := by
      have := tapeConst_le
      nlinarith [tapeConst_pos]
    rw [he]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hreal : (s.tapeLength : ℝ) ≤ ((2 : ℝ) ^ 75 + 1) * T ^ 32 :=
    le_trans hmain (le_trans hstep hfin)
  have hcast : ((tapeBudget.atSize S : ℕ) : ℝ) = ((2 : ℝ) ^ 75 + 1) * T ^ 32 := by
    unfold tapeBudget Bit.Budget.atSize
    rw [hT]
    push_cast
    ring
  rw [← hcast] at hreal
  exact_mod_cast hreal

/-- The same bound at the size the target uses. -/
theorem tapeLength_le_budget (s : Estimator.Setup) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1) :
    s.tapeLength ≤ tapeBudget.atSize
      ((randInput s.g.word s.η s.δ).length + ⌈1 / s.η⌉₊ + precision s.δ) := by
  refine tapeLength_le_budget_of s hη0 hη1 hδ0 hδ1 _ ?_ ?_ ?_
  · have h := word_le_randInput s.g.word s.η s.δ
    omega
  · omega
  · omega

end Forest.Est
