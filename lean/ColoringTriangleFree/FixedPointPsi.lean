import ColoringTriangleFree.GeneralSetup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Elementary properties of `ψ(y) = (1 + y) ln(1 + y)/y`

General-purpose facts on `psiFun` and `psiDeriv` (all for `y ≥ 0`):

* `psiFun_zero`, `psiFun_of_pos`, `psiFun_one_div`;
* `hasDerivAt_psiFun`: `ψ' = psiDeriv` on `(0, ∞)`;
* `psiDeriv_nonneg`, `psiDeriv_pos`, `psiDeriv_le_half`, `mul_psiDeriv_eq`, `mul_psiDeriv_lt_one`;
* `one_le_psiFun`, `psiFun_mono`;
* `psiFun_sub_le_half`: `ψ(y') - ψ(y) ≤ (y' - y)/2` for `0 ≤ y ≤ y'`;
* `psiFun_mul_le`: `ψ(λ y) ≤ ψ(y) + ln λ` for `λ ≥ 1`;
* `psiFun_exp_mul_le`: `ψ(e^T y) ≤ ψ(y) + T` for `T ≥ 0`;
* `psiFun_le_one_add_half`, `continuousOn_psiFun`.
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.FP

/-! ### Elementary inequalities for the logarithm -/

/-- `ln(1 + y) ≤ y` for `y ≥ 0`. -/
lemma log_one_add_le {y : ℝ} (hy : 0 ≤ y) : Real.log (1 + y) ≤ y := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + y by linarith)
  linarith

/-- `y/(1 + y) ≤ ln(1 + y)` for `y ≥ 0`. -/
lemma div_le_log_one_add {y : ℝ} (hy : 0 ≤ y) : y / (1 + y) ≤ Real.log (1 + y) := by
  have h1 : (0 : ℝ) < 1 + y := by linarith
  have := Real.one_sub_inv_le_log_of_pos h1
  have h2 : y / (1 + y) = 1 - (1 + y)⁻¹ := by field_simp; ring
  linarith

/-- `0 < ln(1 + y)` for `y > 0`. -/
lemma log_one_add_pos {y : ℝ} (hy : 0 < y) : 0 < Real.log (1 + y) :=
  Real.log_pos (by linarith)

/-- `y - y²/2 ≤ ln(1 + y)` for `y ≥ 0`. -/
lemma sub_sq_half_le_log_one_add {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ Real.log (1 + y) := by
  have hmono : MonotoneOn (fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2) (Set.Ici 0) := by
    have hder : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2)
        (1 / (1 + x) - 1 + x) x := by
      intro x hx
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
        have := h1.log (by linarith : (1 : ℝ) + x ≠ 0)
        simpa using this
      have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const 2
        refine this.congr_deriv ?_
        norm_num
      exact (h2.sub (hasDerivAt_id x)).add h3
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hder x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0 : ℝ) < x := hx
      rw [(hder x hx0.le).deriv]
      have h1 : (0 : ℝ) < 1 + x := by linarith
      have : 1 / (1 + x) - 1 + x = x ^ 2 / (1 + x) := by field_simp; ring
      rw [this]
      positivity
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [add_zero, Real.log_one, sub_zero] at this
  norm_num at this
  linarith

/-- `(1 + y) ln(1 + y) ≤ y + y²/2` for `y ≥ 0`. -/
lemma one_add_mul_log_le {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) * Real.log (1 + y) ≤ y + y ^ 2 / 2 := by
  have hmono : MonotoneOn (fun x : ℝ => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x))
      (Set.Ici 0) := by
    have hder : ∀ x : ℝ, 0 ≤ x →
        HasDerivAt (fun x : ℝ => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x))
        (1 + x - (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)))) x := by
      intro x hx
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
        have := h1.log (by linarith : (1 : ℝ) + x ≠ 0)
        simpa using this
      have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const 2
        refine this.congr_deriv ?_
        norm_num
      exact ((hasDerivAt_id x).add h3).sub (h1.mul h2)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hder x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0 : ℝ) < x := hx
      rw [(hder x hx0.le).deriv]
      have h1 : (0 : ℝ) < 1 + x := by linarith
      have h2 : (1 + x) * (1 / (1 + x)) = 1 := by field_simp
      rw [h2]
      have := log_one_add_le hx0.le
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp only [add_zero, Real.log_one] at this
  norm_num at this
  linarith

/-! ### Values and the derivative of `ψ` -/

@[simp] lemma psiFun_zero : psiFun 0 = 1 := by simp [psiFun]

lemma psiFun_of_ne {y : ℝ} (hy : y ≠ 0) : psiFun y = (1 + y) * Real.log (1 + y) / y := by
  simp [psiFun, hy]

lemma psiFun_of_pos {y : ℝ} (hy : 0 < y) : psiFun y = (1 + y) * Real.log (1 + y) / y :=
  psiFun_of_ne hy.ne'

@[simp] lemma psiDeriv_zero : psiDeriv 0 = 1 / 2 := by simp [psiDeriv]

lemma psiDeriv_of_pos {y : ℝ} (hy : 0 < y) : psiDeriv y = (y - Real.log (1 + y)) / y ^ 2 := by
  simp [psiDeriv, hy.ne']

/-- `ψ(1/s) = Q ln(Q/s)` with `Q = 1 + s`. -/
lemma psiFun_one_div {s : ℝ} (hs : 0 < s) :
    psiFun (1 / s) = (1 + s) * Real.log ((1 + s) / s) := by
  rw [psiFun_of_pos (by positivity)]
  have h1 : (1 : ℝ) + 1 / s = (1 + s) / s := by field_simp; ring
  rw [h1]
  field_simp

/-- `ψ' = psiDeriv` on `(0, ∞)`. -/
lemma hasDerivAt_psiFun {y : ℝ} (hy : 0 < y) : HasDerivAt psiFun (psiDeriv y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := by
    simpa using (hasDerivAt_id y).const_add 1
  have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + y)) y := by
    have := h1.log (by linarith : (1 : ℝ) + y ≠ 0)
    simpa using this
  have h3 := (h1.mul h2).div (hasDerivAt_id y) hy.ne'
  have h4 : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y) / y) (psiDeriv y) y := by
    have h3' : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y) / y) _ y := h3
    refine h3'.congr_deriv ?_
    rw [psiDeriv_of_pos hy]
    have : (0 : ℝ) < 1 + y := by linarith
    simp only [id, Pi.mul_apply]
    field_simp
    ring
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with x hx
  exact psiFun_of_pos hx

lemma differentiableAt_psiFun {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ psiFun y :=
  (hasDerivAt_psiFun hy).differentiableAt

lemma continuousAt_psiFun {y : ℝ} (hy : 0 < y) : ContinuousAt psiFun y :=
  (hasDerivAt_psiFun hy).continuousAt

lemma deriv_psiFun {y : ℝ} (hy : 0 < y) : deriv psiFun y = psiDeriv y :=
  (hasDerivAt_psiFun hy).deriv

/-- `ψ'(y) ≥ 0` for `y ≥ 0`. -/
lemma psiDeriv_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ psiDeriv y := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; norm_num
  · rw [psiDeriv_of_pos h]
    have := log_one_add_le hy
    exact div_nonneg (by linarith) (by positivity)

/-- `ψ'(y) > 0` for `y ≥ 0`. -/
lemma psiDeriv_pos {y : ℝ} (hy : 0 ≤ y) : 0 < psiDeriv y := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; norm_num
  · rw [psiDeriv_of_pos h]
    have h1 : (0 : ℝ) < 1 + y := by linarith
    have h2 : Real.log (1 + y) < y := by
      have := Real.log_lt_sub_one_of_pos h1 (by linarith)
      linarith
    exact div_pos (by linarith) (by positivity)

/-- `ψ'(y) ≤ 1/2` for `y ≥ 0`. -/
lemma psiDeriv_le_half {y : ℝ} (hy : 0 ≤ y) : psiDeriv y ≤ 1 / 2 := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; norm_num
  · rw [psiDeriv_of_pos h, div_le_iff₀ (by positivity)]
    have := sub_sq_half_le_log_one_add hy
    linarith

/-- `y ψ'(y) = 1 - ln(1 + y)/y` for `y > 0`. -/
lemma mul_psiDeriv_eq {y : ℝ} (hy : 0 < y) : y * psiDeriv y = 1 - Real.log (1 + y) / y := by
  rw [psiDeriv_of_pos hy]
  field_simp

/-- `y ψ'(y) < 1` for `y ≥ 0`. -/
lemma mul_psiDeriv_lt_one {y : ℝ} (hy : 0 ≤ y) : y * psiDeriv y < 1 := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; norm_num
  · rw [mul_psiDeriv_eq h]
    have := div_pos (log_one_add_pos h) h
    linarith

/-- `0 ≤ y ψ'(y)` for `y ≥ 0`. -/
lemma mul_psiDeriv_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ y * psiDeriv y :=
  mul_nonneg hy (psiDeriv_nonneg hy)

/-! ### Bounds and monotonicity of `ψ` -/

/-- `ψ(y) ≥ 1` for `y ≥ 0`. -/
lemma one_le_psiFun {y : ℝ} (hy : 0 ≤ y) : 1 ≤ psiFun y := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [psiFun_of_pos h, le_div_iff₀ h]
    have h1 : (0 : ℝ) < 1 + y := by linarith
    have := div_le_log_one_add hy
    rw [div_le_iff₀ h1] at this
    linarith

lemma psiFun_pos {y : ℝ} (hy : 0 ≤ y) : 0 < psiFun y :=
  lt_of_lt_of_le one_pos (one_le_psiFun hy)

lemma psiFun_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ psiFun y := (psiFun_pos hy).le

/-- `ψ(y) ≤ 1 + y/2` for `y ≥ 0`. -/
lemma psiFun_le_one_add_half {y : ℝ} (hy : 0 ≤ y) : psiFun y ≤ 1 + y / 2 := by
  rcases hy.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [psiFun_of_pos h, div_le_iff₀ h]
    have := one_add_mul_log_le hy
    nlinarith

lemma monotoneOn_psiFun_Ioi : MonotoneOn psiFun (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (continuousAt_psiFun hx).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (differentiableAt_psiFun hx).differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : (0 : ℝ) < x := hx
    rw [deriv_psiFun hx0]
    exact psiDeriv_nonneg hx0.le

/-- `ψ` is nondecreasing on `[0, ∞)`. -/
lemma psiFun_mono {y y' : ℝ} (hy : 0 ≤ y) (hyy' : y ≤ y') : psiFun y ≤ psiFun y' := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, psiFun_zero]
    exact one_le_psiFun (hy.trans hyy')
  · exact monotoneOn_psiFun_Ioi (Set.mem_Ioi.mpr h) (Set.mem_Ioi.mpr (h.trans_le hyy')) hyy'

lemma monotoneOn_psiFun : MonotoneOn psiFun (Set.Ici 0) :=
  fun _ hx _ _ hxy => psiFun_mono hx hxy

/-- `ψ(y') - ψ(y) ≤ (y' - y)/2` for `0 ≤ y ≤ y'`. -/
lemma psiFun_sub_le_half {y y' : ℝ} (hy : 0 ≤ y) (hyy' : y ≤ y') :
    psiFun y' - psiFun y ≤ (y' - y) / 2 := by
  rcases hy.eq_or_lt with h | h
  · rw [← h, psiFun_zero]
    have := psiFun_le_one_add_half (hy.trans hyy')
    linarith
  · have hanti : AntitoneOn (fun x : ℝ => psiFun x - x / 2) (Set.Ioi 0) := by
      have hder : ∀ x : ℝ, 0 < x →
          HasDerivAt (fun x : ℝ => psiFun x - x / 2) (psiDeriv x - 1 / 2) x := by
        intro x hx
        have h3 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
        exact (hasDerivAt_psiFun hx).sub h3
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
      · intro x hx
        exact (hder x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        exact (hder x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        have hx0 : (0 : ℝ) < x := hx
        rw [(hder x hx0).deriv]
        have := psiDeriv_le_half hx0.le
        linarith
    have := hanti (Set.mem_Ioi.mpr h) (Set.mem_Ioi.mpr (h.trans_le hyy')) hyy'
    simp only at this
    linarith

/-- `|ψ(y') - ψ(y)| ≤ |y' - y|/2` for `y, y' ≥ 0`. -/
lemma abs_psiFun_sub_le_half {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    |psiFun y' - psiFun y| ≤ |y' - y| / 2 := by
  rcases le_total y y' with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (psiFun_mono hy h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact psiFun_sub_le_half hy h
  · rw [abs_of_nonpos (sub_nonpos.mpr (psiFun_mono hy' h)), abs_of_nonpos (sub_nonpos.mpr h)]
    have := psiFun_sub_le_half hy' h
    linarith

/-- `ψ(y) - ln y` is nonincreasing on `(0, ∞)`. -/
lemma antitoneOn_psiFun_sub_log : AntitoneOn (fun x : ℝ => psiFun x - Real.log x) (Set.Ioi 0) := by
  have hder : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun x : ℝ => psiFun x - Real.log x) (psiDeriv x - x⁻¹) x := by
    intro x hx
    exact (hasDerivAt_psiFun hx).sub (Real.hasDerivAt_log hx.ne')
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (hder x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hder x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : (0 : ℝ) < x := hx
    rw [(hder x hx0).deriv]
    have h1 := mul_psiDeriv_lt_one hx0.le
    have h2 : psiDeriv x - x⁻¹ = (x * psiDeriv x - 1) / x := by field_simp
    rw [h2]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hx0.le

/-- `ψ(λ y) ≤ ψ(y) + ln λ` for `y ≥ 0` and `λ ≥ 1`. -/
lemma psiFun_mul_le {y lam : ℝ} (hy : 0 ≤ y) (hlam : 1 ≤ lam) :
    psiFun (lam * y) ≤ psiFun y + Real.log lam := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hlam
  rcases hy.eq_or_lt with h | h
  · rw [← h, mul_zero]
    have := Real.log_nonneg hlam
    linarith
  · have hle : y ≤ lam * y := by nlinarith
    have := antitoneOn_psiFun_sub_log (Set.mem_Ioi.mpr h)
      (Set.mem_Ioi.mpr (mul_pos hlam0 h)) hle
    simp only at this
    rw [Real.log_mul hlam0.ne' h.ne'] at this
    linarith

/-- `ψ(e^T y) ≤ ψ(y) + T` for `y ≥ 0` and `T ≥ 0`. -/
lemma psiFun_exp_mul_le {y T : ℝ} (hy : 0 ≤ y) (hT : 0 ≤ T) :
    psiFun (Real.exp T * y) ≤ psiFun y + T := by
  have := psiFun_mul_le hy (Real.one_le_exp hT)
  rwa [Real.log_exp] at this

/-- `ψ(y') ≤ ψ(y) + T` whenever `0 ≤ y' ≤ e^T y` and `T ≥ 0`. -/
lemma psiFun_le_add_of_le_exp_mul {y y' T : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (hT : 0 ≤ T)
    (h : y' ≤ Real.exp T * y) : psiFun y' ≤ psiFun y + T :=
  (psiFun_mono hy' h).trans (psiFun_exp_mul_le hy hT)

/-- `ψ` is continuous on `[0, ∞)`. -/
lemma continuousOn_psiFun : ContinuousOn psiFun (Set.Ici 0) := by
  intro x hx
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h | h
  · subst h
    rw [ContinuousWithinAt, psiFun_zero]
    have hlow : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ici 0), (1 : ℝ) ≤ psiFun y := by
      filter_upwards [self_mem_nhdsWithin] with y hy using one_le_psiFun hy
    have hup : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ici 0), psiFun y ≤ 1 + y / 2 := by
      filter_upwards [self_mem_nhdsWithin] with y hy using psiFun_le_one_add_half hy
    have hlim : Filter.Tendsto (fun y : ℝ => 1 + y / 2) (nhdsWithin (0 : ℝ) (Set.Ici 0))
        (nhds 1) := by
      have : Filter.Tendsto (fun y : ℝ => 1 + y / 2) (nhds (0 : ℝ)) (nhds (1 + 0 / 2)) :=
        (continuous_const.add (continuous_id.div_const 2)).tendsto 0
      simp only [zero_div, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hup
  · exact (continuousAt_psiFun h).continuousWithinAt

end ColoringTriangleFree.FP
