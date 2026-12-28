import Proofs.EstSign

/-!
# Est: the tape-length bound (target (4))

Scaffolding toward `tape_bound`: `s.tapeLength ≤ C · N⁹ · η⁻⁴ · log(N/η)³ · (1+log(1/δ))`.

Stage 1 here: structural `ℕ → ℝ` bounds on the parts of `N = g.N`, and the
real-analysis scaffolding (positivity of `log (N/η)`, the generic
ceiling/`cLog` bound).
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable (s : Estimator.Setup)

/-! ### Structural bounds on `N = g.N = n + |E| + Q + 2`. -/

theorem two_le_N : (2 : ℝ) ≤ (s.g.N : ℝ) := by
  have : 2 ≤ s.g.N := by unfold Forest.CountInput.N; omega
  exact_mod_cast this

theorem one_le_N : (1 : ℝ) ≤ (s.g.N : ℝ) := le_trans (by norm_num) (two_le_N s)

theorem N_pos : (0 : ℝ) < (s.g.N : ℝ) := lt_of_lt_of_le (by norm_num) (two_le_N s)

theorem n1_le_N : (s.g.n : ℝ) + 1 ≤ (s.g.N : ℝ) := by
  have : s.g.n + 1 ≤ s.g.N := by unfold Forest.CountInput.N; omega
  exact_mod_cast this

theorem E1_le_N : (s.g.activeEdges.card : ℝ) + 1 ≤ (s.g.N : ℝ) := by
  have : s.g.activeEdges.card + 1 ≤ s.g.N := by unfold Forest.CountInput.N; omega
  exact_mod_cast this

theorem Q1_le_N : (s.g.Q : ℝ) + 1 ≤ (s.g.N : ℝ) := by
  have : s.g.Q + 1 ≤ s.g.N := by unfold Forest.CountInput.N; omega
  exact_mod_cast this

theorem Q_le_N : (s.g.Q : ℝ) ≤ (s.g.N : ℝ) := le_trans (by linarith) (Q1_le_N s)

theorem h_le_n_nat : s.h ≤ s.g.n := by
  unfold Estimator.Setup.h
  exact le_trans (Finset.card_le_univ _) (by simp)

theorem h_le_N : (s.h : ℝ) ≤ (s.g.N : ℝ) := by
  have : s.h ≤ s.g.N := by
    have h1 := h_le_n_nat s
    have : s.g.n ≤ s.g.N := by unfold Forest.CountInput.N; omega
    omega
  exact_mod_cast this

/-! ### Logarithmic scaffolding. -/

/-- `log N ≥ 0`. -/
theorem logN_nonneg : 0 ≤ Real.log (s.g.N : ℝ) := Real.log_nonneg (one_le_N s)

/-- `1/η > 1`, hence `log (1/η) > 0`. -/
theorem one_lt_inv_eta (hη0 : 0 < s.η) (hη1 : s.η < 1) : (1 : ℝ) < 1 / (s.η : ℝ) := by
  have h0 : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
  have h1 : (s.η : ℝ) < 1 := by exact_mod_cast hη1
  rw [lt_div_iff₀ h0]; linarith

theorem loginv_eta_pos (hη0 : 0 < s.η) (hη1 : s.η < 1) : 0 < Real.log (1 / (s.η : ℝ)) :=
  Real.log_pos (one_lt_inv_eta s hη0 hη1)

/-- `N/η > N ≥ 2`, so `log 2 ≤ log(N/η)`. -/
theorem log2_le_L (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    Real.log 2 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have h0 : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
  have h1 : (s.η : ℝ) < 1 := by exact_mod_cast hη1
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ h0]
  have := two_le_N s
  nlinarith [this]

theorem L_pos (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    0 < Real.log ((s.g.N : ℝ) / (s.η : ℝ)) :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log2_le_L s hη0 hη1)

/-- `log N ≤ log(N/η)` since `1/η ≥ 1`. -/
theorem logN_le_L (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    Real.log (s.g.N : ℝ) ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have h0 : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
  have h1 : (s.η : ℝ) < 1 := by exact_mod_cast hη1
  apply Real.log_le_log (N_pos s)
  rw [le_div_iff₀ h0]
  nlinarith [one_le_N s]

/-- `log(1/η) ≤ log(N/η)`. -/
theorem loginv_eta_le_L (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    Real.log (1 / (s.η : ℝ)) ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have h0 : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff_of_pos_right h0]
  exact one_le_N s

/-- Generic ceiling bound: for `x ≥ 1`, `(cLog x : ℝ) ≤ log x / log 2 + 1`. -/
theorem cLog_le (x : ℚ) (hx : (1 : ℝ) ≤ (x : ℝ)) :
    (Estimator.cLog x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 + 1 := by
  unfold Estimator.cLog
  have hnn : 0 ≤ Real.log (x : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hx) (le_of_lt (Real.log_pos (by norm_num)))
  exact le_of_lt (Nat.ceil_lt_add_one hnn)

/-- If `log x ≤ c·L` and `log 2 ≤ L` with `x ≥ 1`, then `cLog x ≤ (c+1)/log2 · L`. -/
theorem cLog_le_L (x : ℚ) (hx : (1 : ℝ) ≤ (x : ℝ)) (L c : ℝ)
    (hL : Real.log 2 ≤ L) (hc : Real.log (x : ℝ) ≤ c * L) :
    (Estimator.cLog x : ℝ) ≤ (c + 1) / Real.log 2 * L := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (Estimator.cLog x : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 + 1 := cLog_le x hx
  have h3 : (1 : ℝ) ≤ L / Real.log 2 := (one_le_div hlog2).mpr hL
  calc (Estimator.cLog x : ℝ)
      ≤ Real.log (x : ℝ) / Real.log 2 + 1 := h1
    _ ≤ c * L / Real.log 2 + 1 := by gcongr
    _ ≤ c * L / Real.log 2 + L / Real.log 2 := by linarith
    _ = (c + 1) / Real.log 2 * L := by ring

/-! ### The blank weight. -/

/-- `blankWeight = η² / (4096 (n+1)³ (E+1))`. -/
theorem blankWeight_eq :
    (s.blankWeight : ℝ)
      = (s.η : ℝ) ^ 2 / (4096 * ((s.g.n : ℝ) + 1) ^ 3 * ((s.g.activeEdges.card : ℝ) + 1)) := by
  unfold Estimator.Setup.blankWeight Estimator.Setup.θ
  have hn : ((s.g.n : ℝ) + 1) ≠ 0 := by positivity
  have hE : ((s.g.activeEdges.card : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `(n+1)³(E+1) ≤ N⁴`. -/
theorem nE_le_N4 : ((s.g.n : ℝ) + 1) ^ 3 * ((s.g.activeEdges.card : ℝ) + 1) ≤ (s.g.N : ℝ) ^ 4 := by
  have ha : ((s.g.n : ℝ) + 1) ≤ (s.g.N : ℝ) := n1_le_N s
  have hb : ((s.g.activeEdges.card : ℝ) + 1) ≤ (s.g.N : ℝ) := E1_le_N s
  have hN0 : 0 ≤ (s.g.N : ℝ) := le_of_lt (N_pos s)
  have h3 : ((s.g.n : ℝ) + 1) ^ 3 ≤ (s.g.N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) ha 3
  calc ((s.g.n : ℝ) + 1) ^ 3 * ((s.g.activeEdges.card : ℝ) + 1)
      ≤ (s.g.N : ℝ) ^ 3 * (s.g.N : ℝ) := mul_le_mul h3 hb (by positivity) (by positivity)
    _ = (s.g.N : ℝ) ^ 4 := by ring

/-- Multiplicative reciprocal bound: `1/blankWeight ≤ 4096·N⁴/η²`. -/
theorem inv_blankWeight_le (hη0 : 0 < s.η) :
    1 / (s.blankWeight : ℝ) ≤ 4096 * (s.g.N : ℝ) ^ 4 / (s.η : ℝ) ^ 2 := by
  have hη0R : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
  rw [blankWeight_eq s, one_div_div]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  have := nE_le_N4 s
  nlinarith [this, sq_nonneg (s.η : ℝ)]

/-! ### Clean factor bounds. -/

/-- The batch-count factor is controlled by `1 + log(1/δ)`. -/
theorem halfBatches_bound (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1) :
    (2 * s.halfBatches + 1 : ℝ)
      ≤ (8 / Real.log 2 + 9) * (1 + Real.log (1 / (s.δ : ℝ))) := by
  have hδ0R : (0 : ℝ) < (s.δ : ℝ) := by exact_mod_cast hδ0
  have hδ1R : (s.δ : ℝ) < 1 := by exact_mod_cast hδ1
  have h1lt : (1 : ℝ) < 1 / (s.δ : ℝ) := by rw [lt_div_iff₀ hδ0R]; linarith
  have hlogδ : 0 ≤ Real.log (1 / (s.δ : ℝ)) := le_of_lt (Real.log_pos h1lt)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : ((1 / s.δ : ℚ) : ℝ) = 1 / (s.δ : ℝ) := by push_cast; ring
  have hx : (1 : ℝ) ≤ ((1 / s.δ : ℚ) : ℝ) := by rw [hcast]; linarith
  have hc : (Estimator.cLog (1 / s.δ) : ℝ)
      ≤ Real.log (1 / (s.δ : ℝ)) / Real.log 2 + 1 := by
    have h := cLog_le (1 / s.δ) hx; rwa [hcast] at h
  have hhb : (2 * s.halfBatches + 1 : ℝ) = 8 * (Estimator.cLog (1 / s.δ) : ℝ) + 1 := by
    unfold Estimator.Setup.halfBatches; push_cast; ring
  have hdnn : (0 : ℝ) ≤ 8 / Real.log 2 := div_nonneg (by norm_num) (le_of_lt hlog2)
  rw [hhb]
  calc 8 * (Estimator.cLog (1 / s.δ) : ℝ) + 1
      ≤ 8 * (Real.log (1 / (s.δ : ℝ)) / Real.log 2 + 1) + 1 := by
        have := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 8); linarith
    _ = 8 / Real.log 2 * Real.log (1 / (s.δ : ℝ)) + 9 := by ring
    _ ≤ 8 / Real.log 2 * (1 + Real.log (1 / (s.δ : ℝ)))
          + 9 * (1 + Real.log (1 / (s.δ : ℝ))) := by
        have hA : 8 / Real.log 2 * Real.log (1 / (s.δ : ℝ))
            ≤ 8 / Real.log 2 * (1 + Real.log (1 / (s.δ : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hdnn
        nlinarith [hA, hlogδ]
    _ = (8 / Real.log 2 + 9) * (1 + Real.log (1 / (s.δ : ℝ))) := by ring

/-- `log(Q+h) ≤ 2·log(N/η)`. -/
theorem log_Qh_le (hη0 : 0 < s.η) (hη1 : s.η < 1) (hQ : 1 ≤ s.g.Q) :
    Real.log ((s.g.Q : ℝ) + (s.h : ℝ)) ≤ 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have hQR : (1 : ℝ) ≤ (s.g.Q : ℝ) := by exact_mod_cast hQ
  have hh0 : (0 : ℝ) ≤ (s.h : ℝ) := by positivity
  have hpos : (0 : ℝ) < (s.g.Q : ℝ) + (s.h : ℝ) := by linarith
  have hle : (s.g.Q : ℝ) + (s.h : ℝ) ≤ 2 * (s.g.N : ℝ) := by
    have := Q_le_N s; have := h_le_N s; linarith
  calc Real.log ((s.g.Q : ℝ) + (s.h : ℝ))
      ≤ Real.log (2 * (s.g.N : ℝ)) := Real.log_le_log hpos hle
    _ = Real.log 2 + Real.log (s.g.N : ℝ) := Real.log_mul (by norm_num) (ne_of_gt (N_pos s))
    _ ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) + Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
        have h1 := log2_le_L s hη0 hη1; have h2 := logN_le_L s hη0 hη1; linarith
    _ = 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by ring

/-- The color-radius factor `9 + 2r` is `O(log(N/η))`. -/
theorem nine_two_r_bound (hη0 : 0 < s.η) (hη1 : s.η < 1) (hQ : 1 ≤ s.g.Q) :
    (9 + 2 * s.r : ℝ) ≤ (15 / Real.log 2) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hLge : Real.log 2 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := log2_le_L s hη0 hη1
  have hQR : (1 : ℝ) ≤ (s.g.Q : ℝ) := by exact_mod_cast hQ
  have hh0 : (0 : ℝ) ≤ (s.h : ℝ) := by positivity
  have hrcast : (((s.g.Q : ℚ) + s.h : ℚ) : ℝ) = (s.g.Q : ℝ) + (s.h : ℝ) := by push_cast; ring
  have hxr : (1 : ℝ) ≤ (((s.g.Q : ℚ) + s.h : ℚ) : ℝ) := by rw [hrcast]; linarith
  have hr : (s.r : ℝ) ≤ (2 + 1) / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
    unfold Estimator.Setup.r
    refine cLog_le_L _ hxr _ 2 hLge ?_
    rw [hrcast]; exact log_Qh_le s hη0 hη1 hQ
  have h9 : (9 : ℝ) ≤ 9 / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
    have h3 : (1 : ℝ) ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) / Real.log 2 :=
      (one_le_div hlog2).mpr hLge
    have he : (9 : ℝ) / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ))
        = 9 * (Real.log ((s.g.N : ℝ) / (s.η : ℝ)) / Real.log 2) := by ring
    rw [he]; linarith
  calc (9 + 2 * s.r : ℝ)
      ≤ 9 + 2 * ((2 + 1) / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ))) := by linarith [hr]
    _ ≤ 9 / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ))
          + 2 * ((2 + 1) / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ))) := by linarith [h9]
    _ = (15 / Real.log 2) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by ring

/-- The sample-count factor `J` is `O(N/η²)`. -/
theorem J_bound (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.J : ℝ) ≤ 2049 * (s.g.N : ℝ) / (s.η : ℝ) ^ 2 := by
  have hη0R : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
  have hη1R : (s.η : ℝ) < 1 := by exact_mod_cast hη1
  have hη2 : (0 : ℝ) < (s.η : ℝ) ^ 2 := by positivity
  have hargcast : ((32 * s.h / s.accuracy ^ 2 : ℚ) : ℝ) = 2048 * (s.h : ℝ) / (s.η : ℝ) ^ 2 := by
    unfold Estimator.Setup.accuracy
    have : (s.η : ℝ) ≠ 0 := ne_of_gt hη0R
    push_cast; field_simp; ring
  have hqnn : (0 : ℚ) ≤ 32 * (s.h : ℚ) / s.accuracy ^ 2 := by positivity
  have hJq := Nat.ceil_lt_add_one hqnn
  have hJ : (s.J : ℝ) ≤ 2048 * (s.h : ℝ) / (s.η : ℝ) ^ 2 + 1 := by
    have hcast : (s.J : ℝ) < ((32 * (s.h : ℚ) / s.accuracy ^ 2 : ℚ) : ℝ) + 1 := by
      unfold Estimator.Setup.J; exact_mod_cast hJq
    rw [hargcast] at hcast; linarith
  have hhN : (s.h : ℝ) ≤ (s.g.N : ℝ) := h_le_N s
  have hNη : (1 : ℝ) ≤ (s.g.N : ℝ) / (s.η : ℝ) ^ 2 := by
    rw [le_div_iff₀ hη2]; nlinarith [two_le_N s, hη0R, hη1R]
  have hA : 2048 * (s.h : ℝ) / (s.η : ℝ) ^ 2 ≤ 2048 * (s.g.N : ℝ) / (s.η : ℝ) ^ 2 := by gcongr
  calc (s.J : ℝ) ≤ 2048 * (s.h : ℝ) / (s.η : ℝ) ^ 2 + 1 := hJ
    _ ≤ 2048 * (s.g.N : ℝ) / (s.η : ℝ) ^ 2 + (s.g.N : ℝ) / (s.η : ℝ) ^ 2 := by linarith [hA, hNη]
    _ = 2049 * (s.g.N : ℝ) / (s.η : ℝ) ^ 2 := by ring

/-- Master `cLog` bound: if `x ≤ K·(N/η)^p` (with `K ≥ 1`, `x ≥ 1`), then
`cLog x = O(log(N/η))`. -/
theorem cLog_pow_bound (x : ℚ) (K : ℝ) (p : ℕ) (hK : 1 ≤ K)
    (hx1 : (1 : ℝ) ≤ (x : ℝ)) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (hxle : (x : ℝ) ≤ K * ((s.g.N : ℝ) / (s.η : ℝ)) ^ p) :
    (Estimator.cLog x : ℝ)
      ≤ (Real.log K / Real.log 2 + p + 1) / Real.log 2
          * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := log2_le_L s hη0 hη1
  have hη0R : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
  have hNη : 0 < (s.g.N : ℝ) / (s.η : ℝ) := div_pos (N_pos s) hη0R
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hlogx : Real.log (x : ℝ)
      ≤ Real.log K + (p : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
    have h1 : Real.log (x : ℝ) ≤ Real.log (K * ((s.g.N : ℝ) / (s.η : ℝ)) ^ p) :=
      Real.log_le_log hxpos hxle
    rw [Real.log_mul (ne_of_gt (by linarith : (0 : ℝ) < K)) (ne_of_gt (pow_pos hNη p)),
      Real.log_pow] at h1
    linarith
  have hc : Real.log (x : ℝ)
      ≤ (Real.log K / Real.log 2 + p) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
    have h3 : (1 : ℝ) ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) / Real.log 2 :=
      (one_le_div hlog2).mpr hL2
    have hKL : Real.log K
        ≤ Real.log K / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
      have he : Real.log K / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ))
          = Real.log K * (Real.log ((s.g.N : ℝ) / (s.η : ℝ)) / Real.log 2) := by ring
      rw [he]; nlinarith [h3, hlogK]
    nlinarith [hlogx, hKL]
  exact cLog_le_L x hx1 _ (Real.log K / Real.log 2 + p) hL2 hc

end Forest.Est
