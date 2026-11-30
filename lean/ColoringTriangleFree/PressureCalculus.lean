import ColoringTriangleFree.GeneralDefs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Theorem P (pressure bound): scalar calculus

* `pU y r = ((1 + y)^r - 1)/y` (`= r` for `y = 0`), its derivative `pU'`, the logarithmic
  derivative `pW = pU'/pU` and `pZ = pW/(1 + pU y)`; the identity `pW' = -pW pZ`, the value
  `pW y 1 = ψ(y)` and the elementary bounds used in the proof of Theorem P.
* `log_gap_of_near_convex`: if `(ln F)'' ≥ -η` on `[a, b]` then
  `ln F(b) - ln F(a) ≤ (b - a) (ln F)'(b) + η (b - a)²/2`.
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Scalar

/-- `u(r) = ((1 + y)^r - 1)/y`, and `u(r) = r` if `y = 0`. -/
noncomputable def pU (y r : ℝ) : ℝ :=
  if y = 0 then r else (Real.exp (r * Real.log (1 + y)) - 1) / y

/-- The derivative of `pU y`. -/
noncomputable def pU' (y r : ℝ) : ℝ :=
  if y = 0 then 1 else Real.exp (r * Real.log (1 + y)) * Real.log (1 + y) / y

/-- `w = u'/u`. -/
noncomputable def pW (y r : ℝ) : ℝ := pU' y r / pU y r

/-- `z = w/(1 + u y)`. -/
noncomputable def pZ (y r : ℝ) : ℝ := pW y r / (1 + pU y r * y)

lemma pU_of_ne {y : ℝ} (hy : y ≠ 0) (r : ℝ) :
    pU y r = (Real.exp (r * Real.log (1 + y)) - 1) / y := by
  unfold pU; rw [if_neg hy]

lemma pU_of_zero (r : ℝ) : pU 0 r = r := by
  unfold pU; rw [if_pos rfl]

lemma pU'_of_ne {y : ℝ} (hy : y ≠ 0) (r : ℝ) :
    pU' y r = Real.exp (r * Real.log (1 + y)) * Real.log (1 + y) / y := by
  unfold pU'; rw [if_neg hy]

lemma pU'_of_zero (r : ℝ) : pU' 0 r = 1 := by
  unfold pU'; rw [if_pos rfl]

lemma log_one_add_pos {y : ℝ} (hy : 0 < y) : 0 < Real.log (1 + y) :=
  Real.log_pos (by linarith)

lemma log_one_add_le {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ y := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + y)
  linarith

lemma le_log_one_add {y : ℝ} (hy : 0 ≤ y) : y / (1 + y) ≤ Real.log (1 + y) := by
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + y)
  have h2 : 1 - (1 + y)⁻¹ = y / (1 + y) := by
    have : (1 + y) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Bernoulli: `(1 + y)^r ≤ 1 + r y` for `0 ≤ r ≤ 1`. -/
lemma exp_mul_log_le {y r : ℝ} (hy : 0 ≤ y) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp (r * Real.log (1 + y)) ≤ 1 + r * y := by
  have h := convexOn_exp.2 (Set.mem_univ (Real.log (1 + y))) (Set.mem_univ (0 : ℝ)) hr0
    (sub_nonneg.mpr hr1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [Real.exp_log (by linarith)] at h
  linarith

lemma pU_zero (y : ℝ) : pU y 0 = 0 := by
  unfold pU
  split_ifs <;> simp

lemma pU_one {y : ℝ} (hy : 0 ≤ y) : pU y 1 = 1 := by
  by_cases h0 : y = 0
  · subst h0; exact pU_of_zero 1
  · rw [pU_of_ne h0, one_mul, Real.exp_log (by linarith)]
    field_simp
    ring

lemma one_add_pU_mul {y : ℝ} (hy : 0 ≤ y) (r : ℝ) :
    1 + pU y r * y = Real.exp (r * Real.log (1 + y)) := by
  by_cases h0 : y = 0
  · subst h0; simp
  · rw [pU_of_ne h0]
    field_simp
    ring

lemma pU_pos {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) : 0 < pU y r := by
  by_cases h0 : y = 0
  · subst h0; rw [pU_of_zero]; exact hr
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    rw [pU_of_ne h0]
    refine div_pos ?_ hy'
    have : (1 : ℝ) < Real.exp (r * Real.log (1 + y)) :=
      Real.one_lt_exp_iff.mpr (mul_pos hr (log_one_add_pos hy'))
    linarith

lemma pU_le {y r : ℝ} (hy : 0 ≤ y) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : pU y r ≤ r := by
  by_cases h0 : y = 0
  · subst h0; rw [pU_of_zero]
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    rw [pU_of_ne h0, div_le_iff₀ hy']
    have := exp_mul_log_le hy hr0 hr1
    linarith

lemma pU_nonneg {y r : ℝ} (hy : 0 ≤ y) (hr0 : 0 ≤ r) : 0 ≤ pU y r := by
  rcases hr0.eq_or_lt with h | h
  · rw [← h, pU_zero]
  · exact (pU_pos hy h).le

lemma pU'_pos {y : ℝ} (hy : 0 ≤ y) (r : ℝ) : 0 < pU' y r := by
  by_cases h0 : y = 0
  · subst h0; rw [pU'_of_zero]; exact one_pos
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    rw [pU'_of_ne h0]
    exact div_pos (mul_pos (Real.exp_pos _) (log_one_add_pos hy')) hy'

lemma hasDerivAt_pU (y r : ℝ) : HasDerivAt (pU y) (pU' y r) r := by
  by_cases h0 : y = 0
  · subst h0
    have hfun : pU 0 = fun r => r := by funext t; exact pU_of_zero t
    rw [hfun, pU'_of_zero]
    exact hasDerivAt_id' r
  · have hfun : pU y = fun r => (Real.exp (r * Real.log (1 + y)) - 1) / y := by
      funext t; exact pU_of_ne h0 t
    rw [hfun, pU'_of_ne h0]
    have hmul : HasDerivAt (fun s : ℝ => s * Real.log (1 + y)) (Real.log (1 + y)) r := by
      simpa using (hasDerivAt_id' r).mul_const (Real.log (1 + y))
    have hexp := hmul.exp
    have hsub := hexp.fun_sub (hasDerivAt_const r (1 : ℝ))
    have hdiv := hsub.div_const y
    refine hdiv.congr_deriv ?_
    ring

lemma pW_pos {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) : 0 < pW y r :=
  div_pos (pU'_pos hy r) (pU_pos hy hr)

lemma pZ_pos {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) : 0 < pZ y r := by
  unfold pZ
  rw [one_add_pU_mul hy]
  exact div_pos (pW_pos hy hr) (Real.exp_pos _)

lemma pZ_mul {y : ℝ} (hy : 0 ≤ y) (r : ℝ) : pZ y r * (1 + pU y r * y) = pW y r := by
  unfold pZ
  have : (1 + pU y r * y) ≠ 0 := by rw [one_add_pU_mul hy]; exact (Real.exp_pos _).ne'
  field_simp

lemma pZ_le_pW {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) : pZ y r ≤ pW y r := by
  have h1 := pZ_mul hy r
  have h2 : 0 ≤ pZ y r * (pU y r * y) :=
    mul_nonneg (pZ_pos hy hr).le (mul_nonneg (pU_pos hy hr).le hy)
  nlinarith

private lemma pW_deriv_alg {E L y : ℝ} (hy : y ≠ 0) (hE : E ≠ 0) (hE1 : E - 1 ≠ 0) :
    (E * L * L / y * ((E - 1) / y) - E * L / y * (E * L / y)) / ((E - 1) / y) ^ 2 =
      -(E * L / y / ((E - 1) / y) * (E * L / y / ((E - 1) / y) / E)) := by
  field_simp
  ring

lemma hasDerivAt_pW {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) :
    HasDerivAt (pW y) (-(pW y r * pZ y r)) r := by
  by_cases h0 : y = 0
  · subst h0
    have hfun : pW 0 = fun r => 1 / r := by
      funext t; unfold pW; rw [pU'_of_zero, pU_of_zero]
    have hval : -(pW 0 r * pZ 0 r) = -1 / r ^ 2 := by
      unfold pZ pW
      rw [pU'_of_zero, pU_of_zero]
      have := hr.ne'
      field_simp
      ring
    rw [hval, hfun]
    have h := (hasDerivAt_const r (1 : ℝ)).fun_div (hasDerivAt_id' r) hr.ne'
    refine h.congr_deriv ?_
    simp
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    set L := Real.log (1 + y) with hL
    have hLpos : 0 < L := log_one_add_pos hy'
    have hmul : HasDerivAt (fun s : ℝ => s * L) L r := by
      simpa using (hasDerivAt_id' r).mul_const L
    have hexp := hmul.exp
    have hU' : HasDerivAt (pU' y) (Real.exp (r * L) * L * L / y) r := by
      have hfun : pU' y = fun r => Real.exp (r * L) * L / y := by
        funext t; exact pU'_of_ne h0 t
      rw [hfun]
      exact (hexp.mul_const L).div_const y
    have hdiv := hU'.fun_div (hasDerivAt_pU y r) (pU_pos hy hr).ne'
    have hval : (Real.exp (r * L) * L * L / y * pU y r - pU' y r * pU' y r) / pU y r ^ 2 =
        -(pW y r * pZ y r) := by
      unfold pZ pW
      rw [one_add_pU_mul hy, pU_of_ne h0, pU'_of_ne h0, ← hL]
      have hE1 : Real.exp (r * L) - 1 ≠ 0 := by
        have : (1 : ℝ) < Real.exp (r * L) := Real.one_lt_exp_iff.mpr (mul_pos hr hLpos)
        linarith
      exact pW_deriv_alg h0 (Real.exp_pos _).ne' hE1
    exact hdiv.congr_deriv hval

lemma pW_le {y r : ℝ} (hy : 0 ≤ y) (hr0 : 0 < r) (hr1 : r ≤ 1) : pW y r ≤ (1 + y) / r := by
  by_cases h0 : y = 0
  · subst h0
    unfold pW
    rw [pU'_of_zero, pU_of_zero]
    simp
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    set L := Real.log (1 + y) with hL
    have hLpos : 0 < L := log_one_add_pos hy'
    have hE := exp_mul_log_le hy hr0.le hr1
    have hE1 : r * L ≤ Real.exp (r * L) - 1 := by linarith [Real.add_one_le_exp (r * L)]
    have hrL : 0 < r * L := mul_pos hr0 hLpos
    unfold pW
    rw [pU_of_ne h0, pU'_of_ne h0, ← hL]
    have e : Real.exp (r * L) * L / y / ((Real.exp (r * L) - 1) / y) =
        Real.exp (r * L) * L / (Real.exp (r * L) - 1) := by
      have : Real.exp (r * L) - 1 ≠ 0 := by linarith
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) hr0]
    have h1 : Real.exp (r * L) ≤ 1 + y := by nlinarith
    calc Real.exp (r * L) * L * r = Real.exp (r * L) * (r * L) := by ring
      _ ≤ (1 + y) * (r * L) := mul_le_mul_of_nonneg_right h1 hrL.le
      _ ≤ (1 + y) * (Real.exp (r * L) - 1) := mul_le_mul_of_nonneg_left hE1 (by linarith)

lemma pW_one {y : ℝ} (hy : 0 ≤ y) : pW y 1 = psiFun y := by
  unfold pW psiFun
  by_cases h0 : y = 0
  · subst h0; rw [pU'_of_zero, pU_of_zero]; simp
  · rw [pU_one hy, pU'_of_ne h0, if_neg h0, one_mul, Real.exp_log (by linarith), div_one]

lemma psiFun_ge_one {y : ℝ} (hy : 0 ≤ y) : 1 ≤ psiFun y := by
  unfold psiFun
  by_cases h0 : y = 0
  · rw [if_pos h0]
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    rw [if_neg h0, le_div_iff₀ hy']
    have h := le_log_one_add hy
    rw [div_le_iff₀ (by linarith)] at h
    linarith

lemma psiFun_le {y : ℝ} (hy : 0 ≤ y) : psiFun y ≤ 1 + y := by
  unfold psiFun
  by_cases h0 : y = 0
  · rw [if_pos h0]; linarith
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    rw [if_neg h0, div_le_iff₀ hy']
    exact mul_le_mul_of_nonneg_left (log_one_add_le hy) (by linarith)

/-- `r w(r) ≤ w(1) = ψ(y)` for `0 < r ≤ 1`. -/
lemma pW_le_psi {y r : ℝ} (hy : 0 ≤ y) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    pW y r ≤ psiFun y / r := by
  by_cases h0 : y = 0
  · subst h0
    unfold pW psiFun
    rw [pU'_of_zero, pU_of_zero, if_pos rfl]
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    set L := Real.log (1 + y) with hL
    have hLpos : 0 < L := log_one_add_pos hy'
    have hrL : 0 < r * L := mul_pos hr0 hLpos
    have hEgt : 1 < Real.exp (r * L) := Real.one_lt_exp_iff.mpr hrL
    -- Bernoulli with exponent `1 - r`
    have hB := exp_mul_log_le hy (sub_nonneg.mpr hr1) (by linarith : 1 - r ≤ 1)
    rw [← hL] at hB
    have hsplit : Real.exp ((1 - r) * L) * Real.exp (r * L) = 1 + y := by
      rw [← Real.exp_add]
      have : (1 - r) * L + r * L = L := by ring
      rw [this, hL, Real.exp_log (by linarith)]
    unfold pW psiFun
    rw [pU_of_ne h0, pU'_of_ne h0, if_neg h0, ← hL]
    have e : Real.exp (r * L) * L / y / ((Real.exp (r * L) - 1) / y) =
        Real.exp (r * L) * L / (Real.exp (r * L) - 1) := by
      have : Real.exp (r * L) - 1 ≠ 0 := by linarith
      field_simp
    rw [e, div_div, div_le_div_iff₀ (by linarith) (mul_pos hy' hr0)]
    -- goal: E L (y r) ≤ (1 + y) L (E - 1)
    have hkey : Real.exp (r * L) * (y * r) ≤ (1 + y) * (Real.exp (r * L) - 1) := by
      have h1 : 1 + y ≤ (1 + (1 - r) * y) * Real.exp (r * L) := by
        rw [← hsplit]
        exact mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
      nlinarith
    calc Real.exp (r * L) * L * (y * r) = L * (Real.exp (r * L) * (y * r)) := by ring
      _ ≤ L * ((1 + y) * (Real.exp (r * L) - 1)) := mul_le_mul_of_nonneg_left hkey hLpos.le
      _ = (1 + y) * L * (Real.exp (r * L) - 1) := by ring

lemma one_sub_pU_le {y r : ℝ} (hy : 0 ≤ y) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - pU y r ≤ (1 - r) * (1 + y) := by
  by_cases h0 : y = 0
  · subst h0; rw [pU_of_zero]; linarith
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    set L := Real.log (1 + y) with hL
    have hB := exp_mul_log_le hy (sub_nonneg.mpr hr1) (by linarith : 1 - r ≤ 1)
    rw [← hL] at hB
    have hE := exp_mul_log_le hy hr0 hr1
    rw [← hL] at hE
    have hsplit : Real.exp ((1 - r) * L) * Real.exp (r * L) = 1 + y := by
      rw [← Real.exp_add]
      have : (1 - r) * L + r * L = L := by ring
      rw [this, hL, Real.exp_log (by linarith)]
    rw [pU_of_ne h0, ← hL]
    have e : 1 - (Real.exp (r * L) - 1) / y = (1 + y - Real.exp (r * L)) / y := by
      field_simp; ring
    rw [e, div_le_iff₀ hy']
    have hEpos := Real.exp_pos (r * L)
    have h1 : 1 + y - Real.exp (r * L) = Real.exp (r * L) * (Real.exp ((1 - r) * L) - 1) := by
      rw [← hsplit]; ring
    rw [h1]
    have h2 : Real.exp ((1 - r) * L) - 1 ≤ (1 - r) * y := by linarith
    have h3 : Real.exp (r * L) ≤ 1 + y := by nlinarith
    have h4 : 0 ≤ (1 - r) * y := mul_nonneg (by linarith) hy
    calc Real.exp (r * L) * (Real.exp ((1 - r) * L) - 1)
        ≤ Real.exp (r * L) * ((1 - r) * y) := mul_le_mul_of_nonneg_left h2 hEpos.le
      _ ≤ (1 + y) * ((1 - r) * y) := mul_le_mul_of_nonneg_right h3 h4
      _ = (1 - r) * (1 + y) * y := by ring

end Scalar

section Integration

/-- If `(ln F)'' ≥ -η` on `(a, b)` then
`ln F(b) - ln F(a) ≤ (b - a) (ln F)'(b) + η (b - a)²/2`. -/
lemma log_gap_of_near_convex {F F' F'' : ℝ → ℝ} {a b η : ℝ} (hab : a < b)
    (hF : ∀ r ∈ Set.Icc a b, HasDerivAt F (F' r) r)
    (hF' : ∀ r ∈ Set.Icc a b, HasDerivAt F' (F'' r) r)
    (hpos : ∀ r ∈ Set.Icc a b, 0 < F r)
    (hconv : ∀ r ∈ Set.Ioo a b, -(η * F r ^ 2) ≤ F'' r * F r - F' r ^ 2) :
    Real.log (F b) - Real.log (F a) ≤ (b - a) * (F' b / F b) + η * (b - a) ^ 2 / 2 := by
  let G : ℝ → ℝ := fun r => Real.log (F r) + η * r ^ 2 / 2
  let G' : ℝ → ℝ := fun r => F' r / F r + η * r
  let G'' : ℝ → ℝ := fun r => (F'' r * F r - F' r * F' r) / F r ^ 2 + η
  have hG : ∀ r ∈ Set.Icc a b, HasDerivAt G (G' r) r := by
    intro r hr
    have h1 := (hF r hr).log (hpos r hr).ne'
    have h2 : HasDerivAt (fun r : ℝ => η * r ^ 2 / 2) (η * r) r := by
      have := ((hasDerivAt_pow 2 r).const_mul η).div_const 2
      refine this.congr_deriv ?_
      simp
      ring
    exact h1.add h2
  have hG' : ∀ r ∈ Set.Icc a b, HasDerivAt G' (G'' r) r := by
    intro r hr
    have h1 := (hF' r hr).fun_div (hF r hr) (hpos r hr).ne'
    have h2 : HasDerivAt (fun r : ℝ => η * r) η r := by
      simpa using (hasDerivAt_id' r).const_mul η
    exact h1.add h2
  have hcont : ContinuousOn G (Set.Icc a b) := fun r hr =>
    (hG r hr).continuousAt.continuousWithinAt
  have hconvex : ConvexOn ℝ (Set.Icc a b) G := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := G') (f'' := G'') (convex_Icc a b) hcont
      ?_ ?_ ?_
    · intro x hx
      exact (hG x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact (hG' x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hFx := hpos x ⟨hx.1.le, hx.2.le⟩
      have h := hconv x hx
      show 0 ≤ (F'' x * F x - F' x * F' x) / F x ^ 2 + η
      have h2 : -η ≤ (F'' x * F x - F' x * F' x) / F x ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
  have hslope := hconvex.slope_le_of_hasDerivAt (Set.left_mem_Icc.mpr hab.le)
    (Set.right_mem_Icc.mpr hab.le) hab (hG b (Set.right_mem_Icc.mpr hab.le))
  rw [slope_def_field, div_le_iff₀ (by linarith)] at hslope
  have hslope' : Real.log (F b) + η * b ^ 2 / 2 - (Real.log (F a) + η * a ^ 2 / 2) ≤
      (F' b / F b + η * b) * (b - a) := hslope
  nlinarith

end Integration

end ColoringTriangleFree
