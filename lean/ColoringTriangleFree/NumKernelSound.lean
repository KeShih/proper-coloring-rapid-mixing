import ColoringTriangleFree.NumDefs

/-!
# Proposition N in Lean: soundness of the numerical kernel

Rounding, `exp`, `log`, `sqrt` bounds, interval operations and tables of `NumKernel.lean`.
-/

namespace ColoringTriangleFree.Num

open Finset

/-! ### Rounding -/

namespace KernelSound

theorem rdDn_eq_div (P : ℕ) (q : ℚ) :
    rdDn P q = (((q * ((2 ^ P : ℕ) : ℚ)).floor : ℤ) : ℚ) / ((2 ^ P : ℕ) : ℚ) := by
  unfold rdDn
  rw [Rat.mkRat_eq_div]

end KernelSound

theorem rdDn_le (P : ℕ) (q : ℚ) : rdDn P q ≤ q := by
  rw [KernelSound.rdDn_eq_div]
  have hd : (0 : ℚ) < ((2 ^ P : ℕ) : ℚ) := by positivity
  rw [div_le_iff₀ hd]
  exact Rat.floor_le _

theorem le_rdUp (P : ℕ) (q : ℚ) : q ≤ rdUp P q := by
  unfold rdUp
  have := rdDn_le P (-q)
  linarith

theorem rdDn_nonneg (P : ℕ) {q : ℚ} (hq : 0 ≤ q) : 0 ≤ rdDn P q := by
  rw [KernelSound.rdDn_eq_div]
  have h1 : (0 : ℤ) ≤ (q * ((2 ^ P : ℕ) : ℚ)).floor :=
    Rat.le_floor_iff.mpr (by rw [Int.cast_zero]; exact mul_nonneg hq (Nat.cast_nonneg _))
  have h2 : (0 : ℚ) ≤ (((q * ((2 ^ P : ℕ) : ℚ)).floor : ℤ) : ℚ) := by exact_mod_cast h1
  exact div_nonneg h2 (Nat.cast_nonneg _)

theorem rdDn_le_cast (P : ℕ) (q : ℚ) : ((rdDn P q : ℚ) : ℝ) ≤ (q : ℝ) := by
  exact_mod_cast rdDn_le P q

theorem le_rdUp_cast (P : ℕ) (q : ℚ) : (q : ℝ) ≤ ((rdUp P q : ℚ) : ℝ) := by
  exact_mod_cast le_rdUp P q

theorem clampQ_le (a b q : ℚ) : clampQ a b q ≤ b := by
  unfold clampQ
  exact min_le_left _ _

theorem le_clampQ {a b : ℚ} (hab : a ≤ b) (q : ℚ) : a ≤ clampQ a b q := by
  unfold clampQ
  exact le_min hab (le_max_left _ _)

/-! ### Exponential, logarithm, square root -/

namespace KernelSound

/-- Invariant of the Taylor loop `expAux`. -/
theorem expAux_bounds (y : ℚ) (hy : 0 ≤ y) :
    ∀ (n m : ℕ) (tlo thi slo shi : ℚ),
      (tlo : ℝ) ≤ (y : ℝ) ^ m / (Nat.factorial m : ℝ) →
      (y : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ (thi : ℝ) →
      (slo : ℝ) ≤ ∑ i ∈ range m, (y : ℝ) ^ i / (Nat.factorial i : ℝ) →
      ∑ i ∈ range m, (y : ℝ) ^ i / (Nat.factorial i : ℝ) ≤ (shi : ℝ) →
      ((expAux y n m tlo thi slo shi).1 : ℝ) ≤
          ∑ i ∈ range (m + n), (y : ℝ) ^ i / (Nat.factorial i : ℝ) ∧
        ∑ i ∈ range (m + n), (y : ℝ) ^ i / (Nat.factorial i : ℝ) +
            2 * ((y : ℝ) ^ (m + n) / (Nat.factorial (m + n) : ℝ)) ≤
          ((expAux y n m tlo thi slo shi).2 : ℝ) := by
  have hy' : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  intro n
  induction n with
  | zero =>
    intro m tlo thi slo shi h1 h2 h3 h4
    simp only [expAux, Nat.add_zero]
    push_cast
    exact ⟨h3, by linarith⟩
  | succ n ih =>
    intro m tlo thi slo shi h1 h2 h3 h4
    simp only [expAux]
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hT : (y : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) =
        (y : ℝ) ^ m / (Nat.factorial m : ℝ) * (y : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      have : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
      field_simp
      ring
    have key := ih (m + 1) (rdDn PX (tlo * y / ((m + 1 : Nat) : Rat)))
        (rdUp PX (thi * y / ((m + 1 : Nat) : Rat))) (slo + tlo) (shi + thi) ?_ ?_ ?_ ?_
    · rw [show m + 1 + n = m + (n + 1) by ring] at key
      exact key
    · calc ((rdDn PX (tlo * y / ((m + 1 : Nat) : Rat)) : ℚ) : ℝ)
          ≤ ((tlo * y / ((m + 1 : Nat) : Rat) : ℚ) : ℝ) := rdDn_le_cast _ _
        _ = (tlo : ℝ) * y / ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (y : ℝ) ^ m / (Nat.factorial m : ℝ) * (y : ℝ) / ((m + 1 : ℕ) : ℝ) := by gcongr
        _ = _ := hT.symm
    · calc (y : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
          = (y : ℝ) ^ m / (Nat.factorial m : ℝ) * (y : ℝ) / ((m + 1 : ℕ) : ℝ) := hT
        _ ≤ (thi : ℝ) * y / ((m + 1 : ℕ) : ℝ) := by gcongr
        _ = ((thi * y / ((m + 1 : Nat) : Rat) : ℚ) : ℝ) := by push_cast; ring
        _ ≤ _ := le_rdUp_cast _ _
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ]; push_cast; linarith

/-- The 22-term Taylor loop encloses `exp y` for `0 ≤ y ≤ 1`. -/
theorem expAux_exp (y : ℚ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((expAux y 22 0 1 1 0 0).1 : ℝ) ≤ Real.exp y ∧
      Real.exp y ≤ ((expAux y 22 0 1 1 0 0).2 : ℝ) := by
  have h := expAux_bounds y hy0 22 0 1 1 0 0 (by simp) (by simp) (by simp) (by simp)
  simp only [Nat.zero_add] at h
  have hy0' : (0 : ℝ) ≤ y := by exact_mod_cast hy0
  have hy1' : (y : ℝ) ≤ 1 := by exact_mod_cast hy1
  constructor
  · exact h.1.trans (Real.sum_le_exp_of_nonneg hy0' 22)
  · have hb := Real.exp_bound' hy0' hy1' (n := 22) (by norm_num)
    refine hb.trans (le_trans ?_ h.2)
    have hF : (0 : ℝ) < (Nat.factorial 22 : ℝ) := by positivity
    have hp : (0 : ℝ) ≤ (y : ℝ) ^ 22 := by positivity
    have e1 : (y : ℝ) ^ 22 * (((22 : ℕ) : ℝ) + 1) / ((Nat.factorial 22 : ℝ) * ((22 : ℕ) : ℝ)) =
        (y : ℝ) ^ 22 / (Nat.factorial 22 : ℝ) * (23 / 22) := by
      push_cast
      field_simp
      ring
    rw [e1]
    have hq : (0 : ℝ) ≤ (y : ℝ) ^ 22 / (Nat.factorial 22 : ℝ) := by positivity
    nlinarith

/-- One squaring step. -/
theorem sqStep_bounds (p : ℚ × ℚ) (E : ℝ) (h0 : 0 ≤ p.1) (h1 : (p.1 : ℝ) ≤ E)
    (h2 : E ≤ (p.2 : ℝ)) :
    0 ≤ (sqStep p).1 ∧ ((sqStep p).1 : ℝ) ≤ E ^ 2 ∧ E ^ 2 ≤ ((sqStep p).2 : ℝ) := by
  have h0' : (0 : ℝ) ≤ p.1 := by exact_mod_cast h0
  simp only [sqStep]
  refine ⟨rdDn_nonneg _ (mul_nonneg h0 h0), ?_, ?_⟩
  · calc ((rdDn PX (p.1 * p.1) : ℚ) : ℝ) ≤ ((p.1 * p.1 : ℚ) : ℝ) := rdDn_le_cast _ _
      _ = (p.1 : ℝ) * p.1 := by push_cast; ring
      _ ≤ E * E := mul_le_mul h1 h1 h0' (h0'.trans h1)
      _ = E ^ 2 := by ring
  · calc E ^ 2 = E * E := by ring
      _ ≤ (p.2 : ℝ) * p.2 := mul_le_mul h2 h2 (h0'.trans h1) ((h0'.trans h1).trans h2)
      _ = ((p.2 * p.2 : ℚ) : ℝ) := by push_cast; ring
      _ ≤ ((rdUp PX (p.2 * p.2) : ℚ) : ℝ) := le_rdUp_cast _ _

theorem expNonneg_eq (x : ℚ) : expNonneg x =
    (max (sqStep (sqStep (sqStep (sqStep (max (expAux (x / 16) 22 0 1 1 0 0).1 1,
      (expAux (x / 16) 22 0 1 1 0 0).2))))).1 1,
     (sqStep (sqStep (sqStep (sqStep (max (expAux (x / 16) 22 0 1 1 0 0).1 1,
      (expAux (x / 16) 22 0 1 1 0 0).2))))).2) := rfl

theorem one_le_expNonneg (x : ℚ) : 1 ≤ (expNonneg x).1 := by
  rw [expNonneg_eq]
  exact le_max_right _ _

theorem expNonneg_bounds (x : ℚ) (h0 : 0 ≤ x) (h16 : x ≤ 16) :
    ((expNonneg x).1 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ ((expNonneg x).2 : ℝ) := by
  have hy0 : 0 ≤ x / 16 := by linarith
  have hy1 : x / 16 ≤ 1 := by linarith
  obtain ⟨hA, hB⟩ := expAux_exp (x / 16) hy0 hy1
  have hy0' : (0 : ℝ) ≤ ((x / 16 : ℚ) : ℝ) := by exact_mod_cast hy0
  have hx0' : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h0
  have s0 := sqStep_bounds (max (expAux (x / 16) 22 0 1 1 0 0).1 1,
      (expAux (x / 16) 22 0 1 1 0 0).2) (Real.exp ((x / 16 : ℚ) : ℝ))
    (le_trans zero_le_one (le_max_right _ _))
    (by rw [Rat.cast_max, Rat.cast_one]; exact max_le hA (Real.one_le_exp hy0')) hB
  have s1 := sqStep_bounds _ _ s0.1 s0.2.1 s0.2.2
  have s2 := sqStep_bounds _ _ s1.1 s1.2.1 s1.2.2
  have s3 := sqStep_bounds _ _ s2.1 s2.2.1 s2.2.2
  have hpow : (((Real.exp ((x / 16 : ℚ) : ℝ) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp (x : ℝ) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow] at s3
  rw [expNonneg_eq]
  constructor
  · push_cast
    exact max_le s3.2.1 (Real.one_le_exp hx0')
  · exact s3.2.2

theorem expCore_bounds (x : ℚ) (h1 : -16 ≤ x) (h2 : x ≤ 16) :
    ((expCore x).1 : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ ((expCore x).2 : ℝ) := by
  unfold expCore
  split_ifs with hx
  · exact expNonneg_bounds x hx h2
  · have hx : x < 0 := lt_of_not_ge hx
    obtain ⟨hB, hC⟩ := expNonneg_bounds (-x) (by linarith) (by linarith)
    have hA : (1 : ℝ) ≤ ((expNonneg (-x)).1 : ℝ) := by exact_mod_cast one_le_expNonneg (-x)
    have hA' : (0 : ℝ) < ((expNonneg (-x)).1 : ℝ) := by linarith
    have hexp : Real.exp (x : ℝ) = 1 / Real.exp ((-x : ℚ) : ℝ) := by
      rw [Rat.cast_neg, Real.exp_neg, one_div, inv_inv]
    constructor
    · calc ((rdDn PX (1 / (expNonneg (-x)).2) : ℚ) : ℝ)
          ≤ ((1 / (expNonneg (-x)).2 : ℚ) : ℝ) := rdDn_le_cast _ _
        _ = 1 / ((expNonneg (-x)).2 : ℝ) := by push_cast; ring
        _ ≤ 1 / Real.exp ((-x : ℚ) : ℝ) := one_div_le_one_div_of_le (Real.exp_pos _) hC
        _ = Real.exp x := hexp.symm
    · calc Real.exp (x : ℝ) = 1 / Real.exp ((-x : ℚ) : ℝ) := hexp
        _ ≤ 1 / ((expNonneg (-x)).1 : ℝ) := one_div_le_one_div_of_le hA' hB
        _ = ((1 / (expNonneg (-x)).1 : ℚ) : ℝ) := by push_cast; ring
        _ ≤ ((rdUp PX (1 / (expNonneg (-x)).1) : ℚ) : ℝ) := le_rdUp_cast _ _

end KernelSound

theorem expLo_le (x : ℚ) : ((expLo x : ℚ) : ℝ) ≤ Real.exp (x : ℝ) := by
  unfold expLo
  split_ifs with h1 h2
  · rw [Rat.cast_zero]
    exact (Real.exp_pos _).le
  · refine (KernelSound.expCore_bounds 16 (by norm_num) (by norm_num)).1.trans ?_
    apply Real.exp_le_exp.mpr
    exact_mod_cast h2.le
  · exact (KernelSound.expCore_bounds x (le_of_not_gt h1) (le_of_not_gt h2)).1

theorem le_expHi (x : ℚ) (hx : x ≤ 16) : Real.exp (x : ℝ) ≤ ((expHi x : ℚ) : ℝ) := by
  unfold expHi
  split_ifs with h1
  · refine le_trans ?_ (KernelSound.expCore_bounds (-16) (by norm_num) (by norm_num)).2
    apply Real.exp_le_exp.mpr
    exact_mod_cast h1.le
  · exact (KernelSound.expCore_bounds x (le_of_not_gt h1) hx).2

theorem one_le_expLo {x : ℚ} (hx : 0 ≤ x) : 1 ≤ expLo x := by
  unfold expLo
  split_ifs with h1 h2
  · linarith
  · unfold expCore
    rw [if_pos (by norm_num)]
    exact KernelSound.one_le_expNonneg 16
  · unfold expCore
    rw [if_pos hx]
    exact KernelSound.one_le_expNonneg x

theorem logLo_le (v : ℚ) (hv : 1 ≤ v) : ((logLo v : ℚ) : ℝ) ≤ Real.log (v : ℝ) := by
  simp only [logLo]
  generalize logApprox v - logEps = c
  have hv' : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  split_ifs with h
  · obtain ⟨_, h2, h3⟩ := h
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (le_expHi c h2).trans (by exact_mod_cast h3)
  · rw [Rat.cast_zero]
    exact Real.log_nonneg hv'

theorem logLo_nonneg (v : ℚ) : 0 ≤ logLo v := by
  simp only [logLo]
  generalize logApprox v - logEps = c
  split_ifs with h
  · exact h.1
  · exact le_refl 0

theorem le_logHi (v : ℚ) (hv : 0 < v) : Real.log (v : ℝ) ≤ ((logHi v : ℚ) : ℝ) := by
  simp only [logHi]
  generalize logApprox v + logEps = c
  have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  split_ifs with h
  · rw [Real.log_le_iff_le_exp hv']
    exact (by exact_mod_cast h.2 : (v : ℝ) ≤ (expLo c : ℝ)).trans (expLo_le c)
  · push_cast
    exact Real.log_le_sub_one_of_pos hv'

theorem sqrtLo_le (q : ℚ) : ((sqrtLo q : ℚ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
  simp only [sqrtLo]
  generalize mkRat (Nat.sqrt (q * ((4 ^ PS : Nat) : Rat)).floor.toNat) (2 ^ PS) = c
  split_ifs with h
  · obtain ⟨h0, h1⟩ := h
    have h0' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h0
    have h1' : (c : ℝ) * c ≤ (q : ℝ) := by exact_mod_cast h1
    calc ((c : ℚ) : ℝ) = Real.sqrt ((c : ℝ) * c) := (Real.sqrt_mul_self h0').symm
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt h1'
  · rw [Rat.cast_zero]
    exact Real.sqrt_nonneg _

theorem sqrtLo_nonneg (q : ℚ) : 0 ≤ sqrtLo q := by
  simp only [sqrtLo]
  generalize mkRat (Nat.sqrt (q * ((4 ^ PS : Nat) : Rat)).floor.toNat) (2 ^ PS) = c
  split_ifs with h
  · exact h.1
  · exact le_refl 0

theorem le_sqrtHi (q : ℚ) : Real.sqrt (q : ℝ) ≤ ((sqrtHi q : ℚ) : ℝ) := by
  simp only [sqrtHi]
  generalize mkRat (Nat.sqrt (q * ((4 ^ PS : Nat) : Rat)).floor.toNat + 1) (2 ^ PS) = c
  split_ifs with h
  · obtain ⟨h0, h1⟩ := h
    have h0' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h0
    have h1' : (q : ℝ) ≤ (c : ℝ) * c := by exact_mod_cast h1
    calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((c : ℝ) * c) := Real.sqrt_le_sqrt h1'
      _ = c := Real.sqrt_mul_self h0'
  · push_cast
    have hM : (1 : ℝ) ≤ max (q : ℝ) 1 := le_max_right _ _
    have hq : (q : ℝ) ≤ max (q : ℝ) 1 * max (q : ℝ) 1 :=
      calc (q : ℝ) ≤ max (q : ℝ) 1 := le_max_left _ _
        _ = max (q : ℝ) 1 * 1 := by ring
        _ ≤ max (q : ℝ) 1 * max (q : ℝ) 1 := mul_le_mul_of_nonneg_left hM (by linarith)
    calc Real.sqrt (q : ℝ) ≤ Real.sqrt (max (q : ℝ) 1 * max (q : ℝ) 1) := Real.sqrt_le_sqrt hq
      _ = max (q : ℝ) 1 := Real.sqrt_mul_self (by linarith)

theorem sqrtHi_nonneg (q : ℚ) : 0 ≤ sqrtHi q := by
  simp only [sqrtHi]
  generalize mkRat (Nat.sqrt (q * ((4 ^ PS : Nat) : Rat)).floor.toNat + 1) (2 ^ PS) = c
  split_ifs with h
  · exact h.1
  · exact le_trans zero_le_one (le_max_right _ _)

/-! ### Intervals -/

namespace KernelSound

/-- A product of two numbers in intervals lies between the minimum and the maximum of the four
endpoint products. -/
theorem mul_mem_minmax {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y)
    (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have k1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy | hy
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hy),
        (mul_le_mul_of_nonneg_right hx2 hy).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hy),
        (mul_le_mul_of_nonpos_right hx1 hy).trans (le_max_left _ _)⟩
  have k2 : ∀ u : ℝ, min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
    intro u
    rcases le_total 0 u with hu | hu
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hu),
        (mul_le_mul_of_nonneg_left hy2 hu).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hu),
        (mul_le_mul_of_nonpos_left hy1 hu).trans (le_max_left _ _)⟩
  constructor
  · calc min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ min (a * y) (b * y) :=
          min_le_min (k2 a).1 (k2 b).1
      _ ≤ x * y := k1.1
  · calc x * y ≤ max (a * y) (b * y) := k1.2
      _ ≤ _ := max_le_max (k2 a).2 (k2 b).2

end KernelSound

theorem QI.mem_ofRat (q : ℚ) : (QI.ofRat q).Mem (q : ℝ) := by
  unfold QI.Mem QI.ofRat
  exact ⟨le_refl _, le_refl _⟩

theorem QI.mem_add {a b : QI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) : (a.add b).Mem (x + y) := by
  unfold QI.Mem at *
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [QI.add]
  constructor
  · calc ((rdDn QI.P (a.lo + b.lo) : ℚ) : ℝ) ≤ ((a.lo + b.lo : ℚ) : ℝ) := rdDn_le_cast _ _
      _ = (a.lo : ℝ) + b.lo := by push_cast; ring
      _ ≤ x + y := add_le_add hx1 hy1
  · calc x + y ≤ (a.hi : ℝ) + b.hi := add_le_add hx2 hy2
      _ = ((a.hi + b.hi : ℚ) : ℝ) := by push_cast; ring
      _ ≤ ((rdUp QI.P (a.hi + b.hi) : ℚ) : ℝ) := le_rdUp_cast _ _

theorem QI.mem_neg {a : QI} {x : ℝ} (hx : a.Mem x) : a.neg.Mem (-x) := by
  unfold QI.Mem at *
  obtain ⟨h1, h2⟩ := hx
  simp only [QI.neg]
  push_cast
  constructor <;> linarith

theorem QI.mem_sub {a b : QI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) : (a.sub b).Mem (x - y) := by
  unfold QI.Mem at *
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [QI.sub]
  constructor
  · calc ((rdDn QI.P (a.lo - b.hi) : ℚ) : ℝ) ≤ ((a.lo - b.hi : ℚ) : ℝ) := rdDn_le_cast _ _
      _ = (a.lo : ℝ) - b.hi := by push_cast; ring
      _ ≤ x - y := by linarith
  · calc x - y ≤ (a.hi : ℝ) - b.lo := by linarith
      _ = ((a.hi - b.lo : ℚ) : ℝ) := by push_cast; ring
      _ ≤ ((rdUp QI.P (a.hi - b.lo) : ℚ) : ℝ) := le_rdUp_cast _ _

theorem QI.mem_mul {a b : QI} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) : (a.mul b).Mem (x * y) := by
  unfold QI.Mem at *
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨k1, k2⟩ := KernelSound.mul_mem_minmax hx1 hx2 hy1 hy2
  simp only [QI.mul]
  constructor
  · refine le_trans (rdDn_le_cast _ _) ?_
    push_cast
    exact k1
  · refine le_trans ?_ (le_rdUp_cast _ _)
    push_cast
    exact k2

theorem QI.mem_smul (q : ℚ) {a : QI} {x : ℝ} (hx : a.Mem x) : (QI.smul q a).Mem ((q : ℝ) * x) := by
  unfold QI.Mem at *
  obtain ⟨h1, h2⟩ := hx
  unfold QI.smul
  split_ifs with hq
  all_goals dsimp only
  · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    constructor
    · refine le_trans (rdDn_le_cast _ _) ?_
      push_cast
      exact mul_le_mul_of_nonneg_left h1 hq'
    · refine le_trans ?_ (le_rdUp_cast _ _)
      push_cast
      exact mul_le_mul_of_nonneg_left h2 hq'
  · have hq' : (q : ℝ) ≤ 0 := by
      have hq : q < 0 := lt_of_not_ge hq
      exact_mod_cast hq.le
    constructor
    · refine le_trans (rdDn_le_cast _ _) ?_
      push_cast
      exact mul_le_mul_of_nonpos_left h2 hq'
    · refine le_trans ?_ (le_rdUp_cast _ _)
      push_cast
      exact mul_le_mul_of_nonpos_left h1 hq'

theorem QI.mem_addQ (q : ℚ) {a : QI} {x : ℝ} (hx : a.Mem x) : (QI.addQ q a).Mem ((q : ℝ) + x) := by
  unfold QI.Mem at *
  obtain ⟨h1, h2⟩ := hx
  simp only [QI.addQ]
  push_cast
  constructor <;> linarith

/-! ### Tables -/

theorem tab_getD {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (h : i < n) :
    (tab n f).getD i d = f i := by
  simp [tab, h]

namespace KernelSound

/-- Invariant of the loop `scanAux`. -/
theorem scanAux_bounds {α : Type} (g : α → ℕ → α) (a : α) :
    ∀ (n i : ℕ) (acc : Array α), acc.size = i + 1 →
      (∀ j (hj : j < acc.size), acc[j] = iter g a j) →
      (scanAux g n i (iter g a i) acc).size = i + 1 + n ∧
        ∀ j (hj : j < (scanAux g n i (iter g a i) acc).size),
          (scanAux g n i (iter g a i) acc)[j] = iter g a j := by
  intro n
  induction n with
  | zero =>
    intro i acc hs he
    simp only [scanAux]
    exact ⟨by omega, he⟩
  | succ n ih =>
    intro i acc hs he
    simp only [scanAux]
    have H := ih (i + 1) (acc.push (iter g a (i + 1))) (by simp [hs]) ?_
    · exact ⟨H.1.trans (by omega), H.2⟩
    · intro j hj
      rw [Array.getElem_push]
      split_ifs with hj'
      · exact he j hj'
      · simp only [Array.size_push] at hj
        have hji : j = i + 1 := by omega
        subst hji
        rfl

end KernelSound

theorem scanTab_getD {α : Type} (g : α → ℕ → α) (a : α) (n k : ℕ) (d : α) (h : k ≤ n) :
    (scanTab g a n).getD k d = iter g a k := by
  have H := KernelSound.scanAux_bounds g a n 0 #[a] (by simp) (by
    intro j hj
    simp only [List.size_toArray, List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    rfl)
  have hk : k < (scanAux g n 0 (iter g a 0) #[a]).size := by rw [H.1]; omega
  show (scanAux g n 0 (iter g a 0) #[a]).getD k d = iter g a k
  rw [← Array.getElem_eq_getD d (h := hk)]
  exact H.2 k hk

end ColoringTriangleFree.Num
