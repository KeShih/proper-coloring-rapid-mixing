import Proofs.EstTape

/-!
# Est: polynomial bounds for the numerical parameters (target (4), stage 2)

Stage 2 of the tape-length bound.  Write `M = N/η`.  Every numerical parameter
of the estimator is bounded here either by an explicit polynomial in `M` (when
it only occurs inside a ceiling logarithm) or by an explicit
`N^a · η^(-b) · log M^c` expression (when it is a factor of `cap`).

The exponents are tight: `cap` carries exactly `N^9 η^(-4) (log M)^3`, so the
powers of `N` and of `η` are tracked separately throughout; no slack is
available for replacing `N` by `M`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-! ### Two small generic facts. -/

/-- Dividing both sides of an inequality by a nonnegative number. -/
theorem div_le_div_same {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [div_eq_mul_one_div a c, div_eq_mul_one_div b c]
  exact mul_le_mul_of_nonneg_right hab (one_div_nonneg.mpr hc)

/-- A four-fold product of bounds. -/
theorem mul_le_mul4 {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₄ : a₄ ≤ b₄)
    (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) :
    a₁ * a₂ * a₃ * a₄ ≤ b₁ * b₂ * b₃ * b₄ :=
  mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ ha₂ hb₁) h₃ ha₃ (mul_nonneg hb₁ hb₂)) h₄ ha₄
    (mul_nonneg (mul_nonneg hb₁ hb₂) hb₃)

/-! ### Generic `cLog` facts. -/

/-- `2 ^ ⌈log₂ x⌉ ≤ 2x` for `x ≥ 1`. -/
theorem two_pow_cLog_le (x : ℚ) (hx : (1 : ℝ) ≤ (x : ℝ)) :
    (2 : ℝ) ^ Estimator.cLog x ≤ 2 * (x : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le one_pos hx
  have hy0 : 0 ≤ Real.log (x : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hx) hlog2.le
  have hceil : ((Estimator.cLog x : ℕ) : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 + 1 := by
    unfold Estimator.cLog
    exact le_of_lt (Nat.ceil_lt_add_one hy0)
  calc (2 : ℝ) ^ Estimator.cLog x
      = (2 : ℝ) ^ ((Estimator.cLog x : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (Real.log (x : ℝ) / Real.log 2 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    _ = (2 : ℝ) ^ (Real.log (x : ℝ) / Real.log 2) * 2 := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
    _ = (x : ℝ) * 2 := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
        rw [show Real.log 2 * (Real.log (x : ℝ) / Real.log 2) = Real.log (x : ℝ) by
              field_simp]
        rw [Real.exp_log hx0]
    _ = 2 * (x : ℝ) := by ring

/-- The crude bound `cLog x ≤ 2x`, used to keep the arguments of the outer
ceiling logarithms polynomial.  It follows from `n ≤ 2 ^ n`. -/
theorem cLog_le_two_mul (x : ℚ) (hx : (1 : ℝ) ≤ (x : ℝ)) :
    (Estimator.cLog x : ℝ) ≤ 2 * (x : ℝ) := by
  have hnat : Estimator.cLog x ≤ 2 ^ Estimator.cLog x := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h1 : (Estimator.cLog x : ℝ) ≤ (2 : ℝ) ^ Estimator.cLog x := by
    have h2 : ((Estimator.cLog x : ℕ) : ℝ) ≤ ((2 ^ Estimator.cLog x : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa using h2
  exact le_trans h1 (two_pow_cLog_le x hx)

variable (s : Estimator.Setup)

/-- `cLog x = O(log (N/η))` for every `x ≤ K (N/η)^p` with `1 ≤ K ≤ 2^m`. -/
theorem cLog_num_bound (x : ℚ) (K c : ℝ) (m p : ℕ) (hK1 : 1 ≤ K) (hKm : K ≤ 2 ^ m)
    (hc : (m : ℝ) + (p : ℝ) + 1 ≤ c) (hx1 : (1 : ℝ) ≤ (x : ℝ))
    (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (hxle : (x : ℝ) ≤ K * ((s.g.N : ℝ) / (s.η : ℝ)) ^ p) :
    (Estimator.cLog x : ℝ) ≤ c / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 ≤ Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := le_of_lt (L_pos s hη0 hη1)
  have hbase := cLog_pow_bound s x K p hK1 hx1 hη0 hη1 hxle
  have hlogK : Real.log K / Real.log 2 ≤ (m : ℝ) := by
    have h1 : Real.log K ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log (by linarith) hKm
    rw [Real.log_pow] at h1
    rw [div_le_iff₀ hlog2]
    linarith
  have hstep : Real.log K / Real.log 2 + (p : ℝ) + 1 ≤ c := by linarith
  have hcoef : (Real.log K / Real.log 2 + (p : ℝ) + 1) / Real.log 2 ≤ c / Real.log 2 :=
    div_le_div_same hstep hlog2.le
  calc (Estimator.cLog x : ℝ)
      ≤ (Real.log K / Real.log 2 + (p : ℝ) + 1) / Real.log 2
          * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := hbase
    _ ≤ c / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef hL0

/-! ### Powers of `N` and `η`. -/

theorem eta_pos_real (hη0 : 0 < s.η) : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0

theorem eta_lt_one_real (hη1 : s.η < 1) : (s.η : ℝ) < 1 := by exact_mod_cast hη1

/-- `1 ≤ N/η`. -/
theorem one_le_M (hη0 : 0 < s.η) (hη1 : s.η < 1) : (1 : ℝ) ≤ (s.g.N : ℝ) / (s.η : ℝ) := by
  rw [le_div_iff₀ (eta_pos_real s hη0)]
  have := two_le_N s
  have := eta_lt_one_real s hη1
  nlinarith

theorem one_le_M_pow (p : ℕ) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (1 : ℝ) ≤ ((s.g.N : ℝ) / (s.η : ℝ)) ^ p :=
  one_le_pow₀ (one_le_M s hη0 hη1)

/-- `N ≤ N/η`. -/
theorem N_le_M (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.g.N : ℝ) ≤ (s.g.N : ℝ) / (s.η : ℝ) := by
  rw [le_div_iff₀ (eta_pos_real s hη0)]
  have := N_pos s
  have := eta_lt_one_real s hη1
  nlinarith

/-- `1/η² ≥ 1`. -/
theorem one_le_inv_eta_sq (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (1 : ℝ) ≤ 1 / (s.η : ℝ) ^ 2 := by
  have h0 := eta_pos_real s hη0
  have h1 := eta_lt_one_real s hη1
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `N^a / η^b ≤ (N/η)^a` whenever `b ≤ a`. -/
theorem pow_div_le_M_pow (a b : ℕ) (hab : b ≤ a) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.g.N : ℝ) ^ a / (s.η : ℝ) ^ b ≤ ((s.g.N : ℝ) / (s.η : ℝ)) ^ a := by
  have h0 := eta_pos_real s hη0
  have h1 := eta_lt_one_real s hη1
  have hpow : (s.η : ℝ) ^ a ≤ (s.η : ℝ) ^ b := pow_le_pow_of_le_one h0.le h1.le hab
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow

/-! ### The blank weight. -/

theorem blankWeight_pos_real (hη0 : 0 < s.η) : (0 : ℝ) < (s.blankWeight : ℝ) := by
  exact_mod_cast blankWeight_pos s hη0

/-- `blankWeight ≤ 1`. -/
theorem blankWeight_le_one (hη0 : 0 < s.η) (hη1 : s.η < 1) : (s.blankWeight : ℝ) ≤ 1 := by
  have h0 := eta_pos_real s hη0
  have h1 := eta_lt_one_real s hη1
  have hn : (0 : ℝ) ≤ (s.g.n : ℝ) := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ (s.g.activeEdges.card : ℝ) := Nat.cast_nonneg _
  rw [blankWeight_eq s, div_le_one (by positivity)]
  have hn3 : (1 : ℝ) ≤ ((s.g.n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  nlinarith

/-! ### The color radius `r`. -/

/-- `2^r ≤ 4N`. -/
theorem two_pow_r_le (hQ : 1 ≤ s.g.Q) : (2 : ℝ) ^ s.r ≤ 4 * (s.g.N : ℝ) := by
  have hQR : (1 : ℝ) ≤ (s.g.Q : ℝ) := by exact_mod_cast hQ
  have hh0 : (0 : ℝ) ≤ (s.h : ℝ) := Nat.cast_nonneg _
  have hcast : (((s.g.Q : ℚ) + (s.h : ℚ) : ℚ) : ℝ) = (s.g.Q : ℝ) + (s.h : ℝ) := by
    push_cast; ring
  have hx : (1 : ℝ) ≤ (((s.g.Q : ℚ) + (s.h : ℚ) : ℚ) : ℝ) := by rw [hcast]; linarith
  have h := two_pow_cLog_le ((s.g.Q : ℚ) + (s.h : ℚ)) hx
  rw [hcast] at h
  have hle : (s.g.Q : ℝ) + (s.h : ℝ) ≤ 2 * (s.g.N : ℝ) := by
    have := Q_le_N s; have := h_le_N s; linarith
  calc (2 : ℝ) ^ s.r = (2 : ℝ) ^ Estimator.cLog ((s.g.Q : ℚ) + (s.h : ℚ)) := rfl
    _ ≤ 2 * ((s.g.Q : ℝ) + (s.h : ℝ)) := h
    _ ≤ 4 * (s.g.N : ℝ) := by linarith

/-- `4^r ≤ 16N²`. -/
theorem four_pow_r_le (hQ : 1 ≤ s.g.Q) : (4 : ℝ) ^ s.r ≤ 16 * (s.g.N : ℝ) ^ 2 := by
  have h := two_pow_r_le s hQ
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ s.r := by positivity
  have h4 : (4 : ℝ) ^ s.r = ((2 : ℝ) ^ s.r) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm 2 s.r]
  rw [h4]
  calc ((2 : ℝ) ^ s.r) ^ 2 ≤ (4 * (s.g.N : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 16 * (s.g.N : ℝ) ^ 2 := by ring

/-! ### The number of stages `k`. -/

theorem one_le_one_add_Q_div_bw (hη0 : 0 < s.η) :
    (1 : ℝ) ≤ ((1 + (s.g.Q : ℚ) / s.blankWeight : ℚ) : ℝ) := by
  have hbw := blankWeight_pos_real s hη0
  have hQ0 : (0 : ℝ) ≤ (s.g.Q : ℝ) := Nat.cast_nonneg _
  push_cast
  have : (0 : ℝ) ≤ (s.g.Q : ℝ) / (s.blankWeight : ℝ) := div_nonneg hQ0 hbw.le
  linarith

/-- `1 + Q/blankWeight ≤ 8192 (N/η)^5`. -/
theorem one_add_Q_div_bw_le (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    ((1 + (s.g.Q : ℚ) / s.blankWeight : ℚ) : ℝ) ≤ 8192 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 5 := by
  have hbw := blankWeight_pos_real s hη0
  have hinv := inv_blankWeight_le s hη0
  have hQ := Q_le_N s
  have hN0 := N_pos s
  have h1 : (s.g.Q : ℝ) / (s.blankWeight : ℝ) ≤ 4096 * (s.g.N : ℝ) ^ 5 / (s.η : ℝ) ^ 2 := by
    have he : (s.g.Q : ℝ) / (s.blankWeight : ℝ) = (s.g.Q : ℝ) * (1 / (s.blankWeight : ℝ)) := by
      ring
    rw [he]
    calc (s.g.Q : ℝ) * (1 / (s.blankWeight : ℝ))
        ≤ (s.g.N : ℝ) * (4096 * (s.g.N : ℝ) ^ 4 / (s.η : ℝ) ^ 2) :=
          mul_le_mul hQ hinv (one_div_nonneg.mpr hbw.le) hN0.le
      _ = 4096 * (s.g.N : ℝ) ^ 5 / (s.η : ℝ) ^ 2 := by ring
  have h2 : (s.g.N : ℝ) ^ 5 / (s.η : ℝ) ^ 2 ≤ ((s.g.N : ℝ) / (s.η : ℝ)) ^ 5 :=
    pow_div_le_M_pow s 5 2 (by norm_num) hη0 hη1
  have h3 : (1 : ℝ) ≤ ((s.g.N : ℝ) / (s.η : ℝ)) ^ 5 := one_le_M_pow s 5 hη0 hη1
  push_cast
  have h4 : 4096 * (s.g.N : ℝ) ^ 5 / (s.η : ℝ) ^ 2
      = 4096 * ((s.g.N : ℝ) ^ 5 / (s.η : ℝ) ^ 2) := by ring
  rw [h4] at h1
  linarith

/-- `k ≤ 19/log 2 · log(N/η)`. -/
theorem k_le (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.k : ℝ) ≤ 19 / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) :=
  cLog_num_bound s (1 + (s.g.Q : ℚ) / s.blankWeight) 8192 19 13 5 (by norm_num) (by norm_num)
    (by norm_num) (one_le_one_add_Q_div_bw s hη0) hη0 hη1 (one_add_Q_div_bw_le s hη0 hη1)

/-- `k ≤ 16384 (N/η)^5`. -/
theorem k_poly (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.k : ℝ) ≤ 16384 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 5 := by
  have h1 : (s.k : ℝ) ≤ 2 * ((1 + (s.g.Q : ℚ) / s.blankWeight : ℚ) : ℝ) :=
    cLog_le_two_mul _ (one_le_one_add_Q_div_bw s hη0)
  have h2 := one_add_Q_div_bw_le s hη0 hη1
  linarith

/-- `1 ≤ k` once some color is available. -/
theorem one_le_k (hQ : 1 ≤ s.g.Q) (hη0 : 0 < s.η) : 1 ≤ s.k := by
  have hbw := blankWeight_pos_real s hη0
  have hQR : (1 : ℝ) ≤ (s.g.Q : ℝ) := by exact_mod_cast hQ
  unfold Estimator.Setup.k Estimator.cLog
  rw [Nat.one_le_ceil_iff]
  refine div_pos (Real.log_pos ?_) (Real.log_pos (by norm_num))
  push_cast
  have : 0 < (s.g.Q : ℝ) / (s.blankWeight : ℝ) := div_pos (by linarith) hbw
  linarith

/-! ### The number of sites times stages, `L = h·k`. -/

/-- `L ≤ 19/log 2 · N · log(N/η)`. -/
theorem L_le (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.L : ℝ) ≤ 19 / Real.log 2 * (s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by
  have hk := k_le s hη0 hη1
  have hh := h_le_N s
  have hk0 : (0 : ℝ) ≤ (s.k : ℝ) := Nat.cast_nonneg _
  have hN0 := N_pos s
  have hcast : (s.L : ℝ) = (s.h : ℝ) * (s.k : ℝ) := by
    unfold Estimator.Setup.L; push_cast; ring
  rw [hcast]
  calc (s.h : ℝ) * (s.k : ℝ)
      ≤ (s.g.N : ℝ) * (19 / Real.log 2 * Real.log ((s.g.N : ℝ) / (s.η : ℝ))) :=
        mul_le_mul hh hk hk0 hN0.le
    _ = 19 / Real.log 2 * (s.g.N : ℝ) * Real.log ((s.g.N : ℝ) / (s.η : ℝ)) := by ring

/-- `L ≤ 16384 (N/η)^6`. -/
theorem L_poly (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.L : ℝ) ≤ 16384 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 6 := by
  have hk := k_poly s hη0 hη1
  have hh : (s.h : ℝ) ≤ (s.g.N : ℝ) / (s.η : ℝ) := le_trans (h_le_N s) (N_le_M s hη0 hη1)
  have hk0 : (0 : ℝ) ≤ (s.k : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ (s.g.N : ℝ) / (s.η : ℝ) := le_trans (by norm_num) (one_le_M s hη0 hη1)
  have hcast : (s.L : ℝ) = (s.h : ℝ) * (s.k : ℝ) := by
    unfold Estimator.Setup.L; push_cast; ring
  rw [hcast]
  calc (s.h : ℝ) * (s.k : ℝ)
      ≤ ((s.g.N : ℝ) / (s.η : ℝ)) * (16384 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 5) :=
        mul_le_mul hh hk hk0 hM0
    _ = 16384 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 6 := by ring

theorem one_le_L (hh : 1 ≤ s.h) (hQ : 1 ≤ s.g.Q) (hη0 : 0 < s.η) : 1 ≤ s.L := by
  unfold Estimator.Setup.L
  calc 1 = 1 * 1 := by norm_num
    _ ≤ s.h * s.k := Nat.mul_le_mul hh (one_le_k s hQ hη0)

/-! ### The number of samples `J`. -/

/-- `J ≤ 4096 (N/η)^2`. -/
theorem J_poly (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    (s.J : ℝ) ≤ 4096 * ((s.g.N : ℝ) / (s.η : ℝ)) ^ 2 := by
  have h1 := J_bound s hη0 hη1
  have hN1 := one_le_N s
  have hNN : (s.g.N : ℝ) ≤ (s.g.N : ℝ) ^ 2 := by nlinarith
  have h2 : (s.g.N : ℝ) / (s.η : ℝ) ^ 2 ≤ (s.g.N : ℝ) ^ 2 / (s.η : ℝ) ^ 2 :=
    div_le_div_same hNN (by positivity)
  have h3 : ((s.g.N : ℝ) / (s.η : ℝ)) ^ 2 = (s.g.N : ℝ) ^ 2 / (s.η : ℝ) ^ 2 := div_pow _ _ 2
  have h4 : 2049 * (s.g.N : ℝ) / (s.η : ℝ) ^ 2 = 2049 * ((s.g.N : ℝ) / (s.η : ℝ) ^ 2) := by ring
  rw [h3]
  rw [h4] at h1
  linarith

theorem one_le_J (hh : 1 ≤ s.h) (hη0 : 0 < s.η) : 1 ≤ s.J := by
  have hacc : (0 : ℚ) < s.accuracy := by
    unfold Estimator.Setup.accuracy; linarith
  have hh' : (0 : ℚ) < (s.h : ℚ) := by exact_mod_cast hh
  unfold Estimator.Setup.J
  rw [Nat.one_le_ceil_iff]
  exact div_pos (by linarith) (pow_pos hacc 2)

end Forest.Est
