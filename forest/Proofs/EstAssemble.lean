import Proofs.EstFailed

/-!
# Est: Proposition `count:assemble` — the deterministic window

Proof of Proposition `count:assemble` in `paper/v4/main.tex`: when the estimate of `Z_{R,λ}`
succeeds, Lemmas 11.2 and 11.3 and (eq:separate) give `|log (Ẑ/Z)| < η/2`, hence relative error
at most `η`.  Here the bookkeeping is done multiplicatively.

* `assemble_real`: abstract real-number form.  With
  `(1 - η/32) Z' ≤ Z ≤ Z'`, `Z' = Z_R · Π_C`, `P ≤ Π_C ≤ P·E`, `E ≤ exp(η/64)`,
  `Z_R ≤ Z_λ ≤ exp(η/32) Z_R` and `(1 - η/8) Z_λ ≤ z ≤ (1 + η/8) Z_λ`, one has `|P z - Z| ≤ η Z`.
* `two_m_theta_le`, `lambda_ratio_le`, `n_m_theta_le`: the parameter inequalities behind the three
  error terms.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- **The window, abstractly.** -/
theorem assemble_real {Z Z' ZR Zl PC P E z η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hsepL : (1 - η / 32) * Z' ≤ Z) (hsepU : Z ≤ Z') (hZ' : Z' = ZR * PC)
    (hP0 : 0 ≤ P) (hPlo : P ≤ PC) (hPhi : PC ≤ P * E) (hE : E ≤ Real.exp (η / 64))
    (hR0 : 0 ≤ ZR) (hRlo : ZR ≤ Zl) (hRhi : Zl ≤ Real.exp (η / 32) * ZR)
    (hzlo : (1 - η / 8) * Zl ≤ z) (hzhi : z ≤ (1 + η / 8) * Zl) :
    |P * z - Z| ≤ η * Z := by
  have hZ'0 : 0 ≤ Z' := by
    rw [hZ']
    exact mul_nonneg hR0 (hP0.trans hPlo)
  have hZ0 : 0 ≤ Z := le_trans (mul_nonneg (by linarith) hZ'0) hsepL
  have hZl0 : 0 ≤ Zl := hR0.trans hRlo
  -- exponential bounds
  have hexp32 : Real.exp (η / 32) * (1 - η / 32) ≤ 1 := by
    have h := Real.add_one_le_exp (-(η / 32))
    have hpos : 0 < Real.exp (η / 32) := Real.exp_pos _
    have hmul : Real.exp (η / 32) * Real.exp (-(η / 32)) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith
  have hexp64 : 1 - η / 64 ≤ Real.exp (-(η / 64)) := by
    have h := Real.add_one_le_exp (-(η / 64))
    linarith
  have hEinv : E * (1 - η / 64) ≤ 1 := by
    have hmul : Real.exp (η / 64) * Real.exp (-(η / 64)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hpos : 0 < Real.exp (-(η / 64)) := Real.exp_pos _
    have h1 : E * Real.exp (-(η / 64)) ≤ 1 := by
      calc E * Real.exp (-(η / 64)) ≤ Real.exp (η / 64) * Real.exp (-(η / 64)) :=
            mul_le_mul_of_nonneg_right hE hpos.le
        _ = 1 := hmul
    rcases le_total 0 E with hE0 | hE0
    · have := mul_le_mul_of_nonneg_left hexp64 hE0
      linarith
    · have : E * (1 - η / 64) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hE0 (by linarith)
      linarith
  rw [abs_le]
  constructor
  · -- lower bound: `P z ≥ (1 - η/8)(1 - η/64) Z ≥ (1 - η) Z`
    have hPz : (1 - η / 8) * (P * ZR) ≤ P * z := by
      have := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hRlo
        (by linarith : (0 : ℝ) ≤ 1 - η / 8)) hzlo) hP0
      nlinarith
    -- `Z ≤ Z' = ZR·PC ≤ ZR·P·E`
    have hZle : Z ≤ ZR * P * E := by
      calc Z ≤ Z' := hsepU
        _ = ZR * PC := hZ'
        _ ≤ ZR * (P * E) := mul_le_mul_of_nonneg_left hPhi hR0
        _ = ZR * P * E := by ring
    -- `(1 - η/64) Z ≤ P ZR`
    have hZ64 : (1 - η / 64) * Z ≤ P * ZR := by
      have hPR0 : 0 ≤ P * ZR := mul_nonneg hP0 hR0
      have h1 : (1 - η / 64) * Z ≤ (1 - η / 64) * (ZR * P * E) :=
        mul_le_mul_of_nonneg_left hZle (by linarith)
      have h2 : (1 - η / 64) * (ZR * P * E) = (P * ZR) * (E * (1 - η / 64)) := by ring
      have h3 : (P * ZR) * (E * (1 - η / 64)) ≤ P * ZR := by
        have := mul_le_mul_of_nonneg_left hEinv hPR0
        linarith
      linarith
    have h4 : (1 - η / 8) * ((1 - η / 64) * Z) ≤ (1 - η / 8) * (P * ZR) :=
      mul_le_mul_of_nonneg_left hZ64 (by linarith)
    have hc : 1 - η ≤ (1 - η / 8) * (1 - η / 64) := by nlinarith [mul_pos hη0 hη0]
    have h5 : (1 - η) * Z ≤ (1 - η / 8) * ((1 - η / 64) * Z) := by
      have := mul_le_mul_of_nonneg_right hc hZ0
      linarith
    linarith
  · -- upper bound: `P z ≤ (1 + η/8) exp(η/32) Z' ≤ (1 + η) Z`
    have hPz : P * z ≤ (1 + η / 8) * (Real.exp (η / 32) * (P * ZR)) := by
      have h1 : P * z ≤ P * ((1 + η / 8) * Zl) := mul_le_mul_of_nonneg_left hzhi hP0
      have h2 : P * ((1 + η / 8) * Zl) ≤ P * ((1 + η / 8) * (Real.exp (η / 32) * ZR)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRhi (by linarith)) hP0
      nlinarith
    have hPR : P * ZR ≤ Z' := by
      rw [hZ']
      nlinarith
    have hpos : 0 < Real.exp (η / 32) := Real.exp_pos _
    -- `exp(η/32) Z' (1 - η/32) ≤ Z'` and `(1 - η/32) Z' ≤ Z`
    have hA : (1 - η / 32) * ((1 - η / 32) * (Real.exp (η / 32) * (P * ZR))) ≤ Z := by
      have h1 : (1 - η / 32) * (Real.exp (η / 32) * (P * ZR)) ≤ P * ZR := by
        have hPR0 : 0 ≤ P * ZR := mul_nonneg hP0 hR0
        nlinarith
      have h2 : (1 - η / 32) * ((1 - η / 32) * (Real.exp (η / 32) * (P * ZR)))
          ≤ (1 - η / 32) * Z' :=
        mul_le_mul_of_nonneg_left (h1.trans hPR) (by linarith)
      linarith
    -- `(1 + η/8) ≤ (1 + η)(1 - η/32)²`
    have hpoly : (1 + η / 8) ≤ (1 + η) * ((1 - η / 32) * (1 - η / 32)) := by
      nlinarith [mul_pos hη0 hη0, mul_pos (mul_pos hη0 hη0) hη0, mul_lt_mul_of_pos_left hη1 hη0]
    have hX0 : 0 ≤ Real.exp (η / 32) * (P * ZR) := mul_nonneg hpos.le (mul_nonneg hP0 hR0)
    have hB : (1 + η / 8) * (Real.exp (η / 32) * (P * ZR))
        ≤ (1 + η) * ((1 - η / 32) * ((1 - η / 32) * (Real.exp (η / 32) * (P * ZR)))) := by
      have := mul_le_mul_of_nonneg_right hpoly hX0
      nlinarith
    have hC : (1 + η) * ((1 - η / 32) * ((1 - η / 32) * (Real.exp (η / 32) * (P * ZR))))
        ≤ (1 + η) * Z := mul_le_mul_of_nonneg_left hA (by linarith)
    linarith

/-! ## The parameter inequalities -/

theorem two_m_theta_le (s : Estimator.Setup) (hη0 : 0 < s.η) :
    2 * (s.g.activeEdges.card : ℚ) * s.θ ≤ s.η / 32 := by
  unfold Estimator.Setup.θ
  have hn : (0 : ℚ) ≤ s.g.n := Nat.cast_nonneg _
  have hm : (0 : ℚ) ≤ s.g.activeEdges.card := Nat.cast_nonneg _
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hn hm, mul_nonneg (mul_nonneg hn hm) hη0.le, mul_nonneg hm hη0.le,
    mul_nonneg hn hη0.le]

theorem lambda_ratio_le (s : Estimator.Setup) (hη0 : 0 < s.η) :
    2 * s.blankWeight * ((s.g.n : ℚ) * s.g.n) / s.θ ≤ s.η / 32 := by
  have hθ : 0 < s.θ := by
    unfold Estimator.Setup.θ
    positivity
  have hn : (0 : ℚ) ≤ s.g.n := Nat.cast_nonneg _
  have hden : 0 < 32 * ((s.g.n : ℚ) + 1) ^ 2 := by positivity
  have hbw : s.blankWeight = s.η * s.θ / (64 * ((s.g.n : ℚ) + 1) ^ 2) := rfl
  have key : (s.g.n : ℚ) * s.g.n ≤ ((s.g.n : ℚ) + 1) ^ 2 := by nlinarith
  have h1 : 2 * s.blankWeight * ((s.g.n : ℚ) * s.g.n) / s.θ
      = s.η * ((s.g.n : ℚ) * s.g.n) / (32 * ((s.g.n : ℚ) + 1) ^ 2) := by
    rw [hbw]
    field_simp
    ring
  rw [h1, div_le_div_iff₀ hden (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left key hη0.le]

theorem n_m_theta_le (s : Estimator.Setup) (hη0 : 0 < s.η) :
    (s.g.n : ℚ) * ((s.g.activeEdges.card : ℚ) * s.θ) ≤ s.η / 64 := by
  unfold Estimator.Setup.θ
  have hn : (0 : ℚ) ≤ s.g.n := Nat.cast_nonneg _
  have hm : (0 : ℚ) ≤ s.g.activeEdges.card := Nat.cast_nonneg _
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hn hm, mul_nonneg (mul_nonneg hn hm) hη0.le, mul_nonneg hm hη0.le,
    mul_nonneg hn hη0.le]

end Forest.Est
