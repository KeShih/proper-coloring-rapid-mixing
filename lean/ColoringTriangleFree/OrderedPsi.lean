import ColoringTriangleFree.GeneralSetup
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6 (general graphs): elementary facts about `ψ` and the constants

* integral representations `ψ(y) = 1 + ∫₀¹ ln(1 + u y) du`, `ψ'(y) = ∫₀¹ u/(1 + u y) du`;
* tangent inequality `ψ(a) ≤ ψ(y) + ψ'(y)(a - y)` (concavity), monotonicity, chord from `0`,
  finite Jensen inequality;
* `ψ(y) - ψ(y₀) ≤ ln(1 + ψ'(y₀)(y - y₀))` (concavity of `exp ∘ ψ`), hence the tangent inequality
  of `G(y) = Q⁻¹ exp(ψ(y)/Q)` at `1/s`: `G(y) ≤ 1/s + ℓ_s (y - 1/s)`;
* numerical facts on `s`, `Q`, `δ`, `b_max`, `ℓ_s`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.OC

/-! ### Integral representations -/

lemma alg_deriv1 (y L R : ℝ) (hy : y ≠ 0) (hR : R ≠ 0) :
    (y * L + R * (y / R) - 1 * y) / y = L := by
  field_simp
  ring

lemma alg_deriv2 (y u R : ℝ) (hy : y ≠ 0) (hR : R ≠ 0) (h : R = 1 + u * y) :
    (1 * y - y / R) / y ^ 2 = u / R := by
  rw [div_eq_div_iff (pow_ne_zero 2 hy) hR]
  have h1 : y / R * R = y := div_mul_cancel₀ y hR
  calc (1 * y - y / R) * R = y * R - y / R * R := by ring
    _ = y * R - y := by rw [h1]
    _ = u * y ^ 2 := by rw [h]; ring

lemma one_add_mul_pos {y u : ℝ} (hy : 0 ≤ y) (hu : u ∈ Set.uIcc (0 : ℝ) 1) : 0 < 1 + u * y := by
  rw [Set.uIcc_of_le zero_le_one] at hu
  have := mul_nonneg hu.1 hy
  linarith

lemma contOn_log (y : ℝ) (hy : 0 ≤ y) :
    ContinuousOn (fun u : ℝ => Real.log (1 + u * y)) (Set.uIcc 0 1) := by
  refine ContinuousOn.log (by fun_prop) ?_
  intro u hu
  exact (one_add_mul_pos hy hu).ne'

lemma contOn_frac (y : ℝ) (hy : 0 ≤ y) :
    ContinuousOn (fun u : ℝ => u / (1 + u * y)) (Set.uIcc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro u hu
  exact (one_add_mul_pos hy hu).ne'

/-- `∫₀¹ ln(1 + u y) du = ψ(y) - 1`. -/
lemma integral_log (y : ℝ) (hy : 0 ≤ y) :
    ∫ u in (0 : ℝ)..1, Real.log (1 + u * y) = psiFun y - 1 := by
  rcases eq_or_lt_of_le hy with h0 | hpos
  · subst h0; simp [psiFun]
  · have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => ((1 + u * y) * Real.log (1 + u * y) - u * y) / y)
          (Real.log (1 + u * y)) u := by
      intro u hu
      have hp := one_add_mul_pos hy hu
      have h1 : HasDerivAt (fun u : ℝ => 1 + u * y) y u := by
        simpa using ((hasDerivAt_id u).mul_const y).const_add 1
      have h2 : HasDerivAt (fun u : ℝ => Real.log (1 + u * y)) (y / (1 + u * y)) u :=
        h1.log hp.ne'
      have h3 := ((h1.mul h2).sub ((hasDerivAt_id u).mul_const y)).div_const y
      refine (h3 : HasDerivAt (fun u : ℝ => ((1 + u * y) * Real.log (1 + u * y) - u * y) / y)
        _ u).congr_deriv ?_
      exact alg_deriv1 y _ _ hpos.ne' hp.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (contOn_log y hy).intervalIntegrable]
    simp only [psiFun, hpos.ne', if_false]
    simp
    field_simp

/-- `∫₀¹ u/(1 + u y) du = ψ'(y)`. -/
lemma integral_frac (y : ℝ) (hy : 0 ≤ y) :
    ∫ u in (0 : ℝ)..1, u / (1 + u * y) = psiDeriv y := by
  rcases eq_or_lt_of_le hy with h0 | hpos
  · subst h0; simp [psiDeriv]
  · have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => (u * y - Real.log (1 + u * y)) / y ^ 2)
          (u / (1 + u * y)) u := by
      intro u hu
      have hp := one_add_mul_pos hy hu
      have h1 : HasDerivAt (fun u : ℝ => 1 + u * y) y u := by
        simpa using ((hasDerivAt_id u).mul_const y).const_add 1
      have h2 : HasDerivAt (fun u : ℝ => Real.log (1 + u * y)) (y / (1 + u * y)) u :=
        h1.log hp.ne'
      have h3 := (((hasDerivAt_id u).mul_const y).sub h2).div_const (y ^ 2)
      refine (h3 : HasDerivAt (fun u : ℝ => (u * y - Real.log (1 + u * y)) / y ^ 2)
        _ u).congr_deriv ?_
      exact alg_deriv2 y u _ hpos.ne' hp.ne' rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (contOn_frac y hy).intervalIntegrable]
    simp only [psiDeriv, hpos.ne', if_false]
    simp

/-! ### Positivity of `ψ'` -/

lemma log_one_add_lt {y : ℝ} (hy : 0 < y) : Real.log (1 + y) < y := by
  have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 1 + y by linarith) (by linarith)
  linarith

lemma psiDeriv_pos {y : ℝ} (hy : 0 ≤ y) : 0 < psiDeriv y := by
  rcases eq_or_lt_of_le hy with h0 | hpos
  · subst h0; simp [psiDeriv]
  · simp only [psiDeriv, hpos.ne', if_false]
    have := log_one_add_lt hpos
    exact div_pos (by linarith) (by positivity)

lemma psiDeriv_mul_lt_one {y : ℝ} (hy : 0 ≤ y) : psiDeriv y * y < 1 := by
  rcases eq_or_lt_of_le hy with h0 | hpos
  · subst h0; simp
  · simp only [psiDeriv, hpos.ne', if_false]
    have hlog : 0 < Real.log (1 + y) := Real.log_pos (by linarith)
    have h1 : (y - Real.log (1 + y)) / y ^ 2 * y = 1 - Real.log (1 + y) / y := by
      field_simp
    rw [h1]
    have : 0 < Real.log (1 + y) / y := div_pos hlog hpos
    linarith

/-! ### Concavity of `ψ` -/

/-- **Tangent inequality** (concavity of `ψ`): `ψ(a) ≤ ψ(y) + ψ'(y)(a - y)` for `a, y ≥ 0`. -/
theorem psiFun_tangent {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    psiFun a ≤ psiFun y + psiDeriv y * (a - y) := by
  have h1 := integral_log a ha
  have h2 := integral_log y hy
  have h3 := integral_frac y hy
  have hmono : ∫ u in (0 : ℝ)..1, Real.log (1 + u * a) ≤
      ∫ u in (0 : ℝ)..1, (Real.log (1 + u * y) + (a - y) * (u / (1 + u * y))) := by
    refine intervalIntegral.integral_mono_on zero_le_one (contOn_log a ha).intervalIntegrable
      (((contOn_log y hy).add (continuousOn_const.mul (contOn_frac y hy))).intervalIntegrable) ?_
    intro u hu
    have hu' : u ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
    have hP := one_add_mul_pos ha hu'
    have hR := one_add_mul_pos hy hu'
    have hlog := Real.log_le_sub_one_of_pos (div_pos hP hR)
    rw [Real.log_div hP.ne' hR.ne'] at hlog
    have e : (1 + u * a) / (1 + u * y) - 1 = (a - y) * (u / (1 + u * y)) := by
      field_simp
      ring
    linarith
  have hi2 : IntervalIntegrable (fun u : ℝ => (a - y) * (u / (1 + u * y))) MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul (contOn_frac y hy)).intervalIntegrable
  rw [intervalIntegral.integral_add (contOn_log y hy).intervalIntegrable hi2,
    intervalIntegral.integral_const_mul] at hmono
  rw [h1, h2, h3] at hmono
  linarith

/-- `ψ` is nondecreasing on `[0, ∞)`. -/
theorem psiFun_mono {a y : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) : psiFun a ≤ psiFun y := by
  have h := psiFun_tangent ha (ha.trans hay)
  have h2 : psiDeriv y * (a - y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (psiDeriv_pos (ha.trans hay)).le (by linarith)
  linarith

lemma psiFun_zero : psiFun 0 = 1 := by simp [psiFun]

lemma psiFun_ge_one {y : ℝ} (hy : 0 ≤ y) : 1 ≤ psiFun y := by
  have := psiFun_mono le_rfl hy
  rwa [psiFun_zero] at this

/-- Chord of `ψ` from `0`: `ψ(d Y) ≥ 1 + d (ψ(Y) - 1)` for `d ∈ [0, 1]`, `Y ≥ 0`. -/
theorem psiFun_chord {d Y : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hY : 0 ≤ Y) :
    1 + d * (psiFun Y - 1) ≤ psiFun (d * Y) := by
  have hm : 0 ≤ d * Y := mul_nonneg hd0 hY
  have h0 := psiFun_tangent (le_refl (0 : ℝ)) hm
  have h1 := psiFun_tangent hY hm
  rw [psiFun_zero] at h0
  have h0' := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 1 - d by linarith)
  have h1' := mul_le_mul_of_nonneg_left h1 hd0
  nlinarith

/-- Finite Jensen inequality for `ψ` with `Δ` terms, `Δ - |N|` of which are at `0`. -/
theorem psiFun_jensen {ι : Type*} (N : Finset ι) (a : ι → ℝ) (ha : ∀ u ∈ N, 0 ≤ a u)
    (D : ℝ) (hD : 0 < D) (hN : (N.card : ℝ) ≤ D) :
    (D - (N.card : ℝ)) / D + (1 / D) * ∑ u ∈ N, psiFun (a u) ≤
      psiFun ((1 / D) * ∑ u ∈ N, a u) := by
  set m : ℝ := (1 / D) * ∑ u ∈ N, a u with hm
  have hm0 : 0 ≤ m := mul_nonneg (by positivity) (Finset.sum_nonneg ha)
  have h0 := psiFun_tangent (le_refl (0 : ℝ)) hm0
  rw [psiFun_zero] at h0
  have hsum : ∑ u ∈ N, psiFun (a u) ≤ ∑ u ∈ N, (psiFun m + psiDeriv m * (a u - m)) :=
    Finset.sum_le_sum fun u hu => psiFun_tangent (ha u hu) hm0
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hS : ∑ u ∈ N, a u = D * m := by rw [hm]; field_simp
  rw [hS] at hsum
  have h1 : (D - (N.card : ℝ)) / D * 1 ≤ (D - (N.card : ℝ)) / D * (psiFun m + psiDeriv m * (0 - m)) :=
    mul_le_mul_of_nonneg_left h0 (div_nonneg (by linarith) hD.le)
  have h2 : (1 / D) * ∑ u ∈ N, psiFun (a u) ≤
      (1 / D) * ((N.card : ℝ) * psiFun m + psiDeriv m * (D * m - (N.card : ℝ) * m)) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have e : (D - (N.card : ℝ)) / D * (psiFun m + psiDeriv m * (0 - m)) +
      (1 / D) * ((N.card : ℝ) * psiFun m + psiDeriv m * (D * m - (N.card : ℝ) * m)) = psiFun m := by
    field_simp
    ring
  linarith

/-! ### Concavity of `exp ∘ ψ` and the tangent of `G` -/

lemma tangent_arg_pos {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 ≤ y₀) :
    0 < 1 + psiDeriv y₀ * (y - y₀) := by
  have h1 := psiDeriv_mul_lt_one hy₀
  have h2 : 0 ≤ psiDeriv y₀ * y := mul_nonneg (psiDeriv_pos hy₀).le hy
  nlinarith

/-- `ψ(y) - ψ(y₀) ≤ ln(1 + ψ'(y₀)(y - y₀))` (Jensen's inequality for `ln`; this is the concavity
of `exp ∘ ψ`). -/
theorem psiFun_sub_le_log {y y₀ : ℝ} (hy : 0 ≤ y) (hy₀ : 0 ≤ y₀) :
    psiFun y - psiFun y₀ ≤ Real.log (1 + psiDeriv y₀ * (y - y₀)) := by
  set c : ℝ := 1 + psiDeriv y₀ * (y - y₀) with hc
  have hcpos : 0 < c := tangent_arg_pos hy hy₀
  have h1 := integral_log y hy
  have h2 := integral_log y₀ hy₀
  have h3 := integral_frac y₀ hy₀
  have hcont : ContinuousOn (fun u : ℝ => Real.log (1 + u * y₀) +
      ((y - y₀) / c) * (u / (1 + u * y₀))) (Set.uIcc 0 1) :=
    (contOn_log y₀ hy₀).add (continuousOn_const.mul (contOn_frac y₀ hy₀))
  have hmono : ∫ u in (0 : ℝ)..1, Real.log (1 + u * y) ≤
      ∫ u in (0 : ℝ)..1, ((Real.log (1 + u * y₀) + ((y - y₀) / c) * (u / (1 + u * y₀))) +
        (Real.log c + 1 / c - 1)) := by
    refine intervalIntegral.integral_mono_on zero_le_one (contOn_log y hy).intervalIntegrable
      ((hcont.add continuousOn_const).intervalIntegrable) ?_
    intro u hu
    have hu' : u ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
    have hP := one_add_mul_pos hy hu'
    have hR := one_add_mul_pos hy₀ hu'
    have hlog := Real.log_le_sub_one_of_pos (div_pos hP (mul_pos hR hcpos))
    rw [Real.log_div hP.ne' (mul_pos hR hcpos).ne', Real.log_mul hR.ne' hcpos.ne'] at hlog
    have e : (1 + u * y) / ((1 + u * y₀) * c) = ((y - y₀) / c) * (u / (1 + u * y₀)) + 1 / c := by
      field_simp
      ring
    rw [e] at hlog
    linarith
  have hi2 : IntervalIntegrable (fun u : ℝ => ((y - y₀) / c) * (u / (1 + u * y₀)))
      MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul (contOn_frac y₀ hy₀)).intervalIntegrable
  rw [intervalIntegral.integral_add hcont.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_add (contOn_log y₀ hy₀).intervalIntegrable hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  rw [h1, h2, h3] at hmono
  have e2 : (y - y₀) / c * psiDeriv y₀ + 1 / c = 1 := by
    have e3 : (y - y₀) / c * psiDeriv y₀ + 1 / c = (1 + psiDeriv y₀ * (y - y₀)) / c := by ring
    rw [e3, ← hc, div_self hcpos.ne']
  simp only [sub_zero, smul_eq_mul, one_mul] at hmono
  linarith

/-- `exp((ψ(y) - ψ(y₀))/Q) ≤ 1 + ψ'(y₀)(y - y₀)/Q` for `Q ≥ 1`. -/
theorem exp_psi_tangent {y y₀ Q : ℝ} (hy : 0 ≤ y) (hy₀ : 0 ≤ y₀) (hQ : 1 ≤ Q) :
    Real.exp ((psiFun y - psiFun y₀) / Q) ≤ 1 + psiDeriv y₀ * (y - y₀) / Q := by
  set c : ℝ := 1 + psiDeriv y₀ * (y - y₀) with hc
  have hcpos : 0 < c := tangent_arg_pos hy hy₀
  have hQpos : 0 < Q := by linarith
  have h1 := psiFun_sub_le_log hy hy₀
  have h2 : (psiFun y - psiFun y₀) / Q ≤ Real.log c / Q :=
    div_le_div_of_nonneg_right h1 hQpos.le
  have h3 := Real.exp_le_exp.mpr h2
  have hconv := convexOn_exp.2 (Set.mem_univ (Real.log c)) (Set.mem_univ (0 : ℝ))
    (show (0 : ℝ) ≤ 1 / Q by positivity)
    (show (0 : ℝ) ≤ 1 - 1 / Q by
      rw [sub_nonneg, div_le_one hQpos]; exact hQ)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, Real.exp_log hcpos] at hconv
  have e : 1 / Q * Real.log c = Real.log c / Q := by ring
  rw [e] at hconv
  have e2 : 1 / Q * c + (1 - 1 / Q) = 1 + psiDeriv y₀ * (y - y₀) / Q := by
    rw [hc]; ring
  linarith

/-! ### Constants -/

lemma sG_pos : (0 : ℝ) < sG := by unfold sG; norm_num
lemma QG_eq : QG = 2311 / 2000 := by unfold QG sG; norm_num
lemma QG_pos : (0 : ℝ) < QG := by rw [QG_eq]; norm_num
lemma one_le_QG : (1 : ℝ) ≤ QG := by rw [QG_eq]; norm_num
lemma deltaG_pos : (0 : ℝ) < deltaG := by unfold deltaG; norm_num
lemma sG_sub_delta : (1 : ℝ) / 7 < sG - deltaG := by unfold sG deltaG; norm_num
lemma sG_sub_delta_pos : (0 : ℝ) < sG - deltaG := by unfold sG deltaG; norm_num
lemma e0G_pos : (0 : ℝ) < e0G := by unfold e0G; norm_num

lemma bMax_eq : bMax sG = QG * Real.exp (-1 / QG) := rfl

lemma bMax_pos : 0 < bMax sG := by
  rw [bMax_eq]; exact mul_pos QG_pos (Real.exp_pos _)

/-- `s < b_max`. -/
lemma sG_lt_bMax : sG < bMax sG := by
  rw [bMax_eq]
  have h := Real.add_one_lt_exp (show (-1 / QG : ℝ) ≠ 0 by
    rw [QG_eq]; norm_num)
  have h2 : QG * (-1 / QG + 1) < QG * Real.exp (-1 / QG) := mul_lt_mul_of_pos_left h QG_pos
  have e : QG * (-1 / QG + 1) = sG := by
    have := QG_pos
    unfold QG at *
    field_simp
    ring
  linarith

/-- `b_max < 1/2`. -/
lemma bMax_lt_half : bMax sG < 1 / 2 := by
  rw [bMax_eq, QG_eq]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2000 / 2311 by norm_num) 4
  have h4 : (2311 / 1000 : ℝ) < Real.exp (2000 / 2311) := by
    refine lt_of_lt_of_le ?_ h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have e : (-1 / (2311 / 2000) : ℝ) = -(2000 / 2311) := by norm_num
  rw [e, Real.exp_neg]
  have hpos := Real.exp_pos (2000 / 2311 : ℝ)
  rw [show (2311 / 2000 : ℝ) * (Real.exp (2000 / 2311))⁻¹ = (2311 / 2000) / Real.exp (2000 / 2311)
    from rfl, div_lt_iff₀ hpos]
  linarith

lemma ellS_pos : 0 < ellS := by
  unfold ellS
  exact div_pos (psiDeriv_pos (by have := sG_pos; positivity)) (mul_pos sG_pos QG_pos)

/-- `ψ(1/s) = Q ln(Q/s)`. -/
lemma psiFun_inv_s : psiFun (1 / sG) = QG * Real.log (QG / sG) := by
  have hs := sG_pos
  have hne : (1 / sG : ℝ) ≠ 0 := by positivity
  simp only [psiFun, hne, if_false]
  have e : (1 + 1 / sG : ℝ) = QG / sG := by
    unfold QG; field_simp; ring
  rw [e]
  field_simp

lemma exp_psiFun_inv_s : Real.exp (psiFun (1 / sG) / QG) = QG / sG := by
  rw [psiFun_inv_s]
  have hQ := QG_pos
  have hs := sG_pos
  rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hQ.ne']
  exact Real.exp_log (div_pos hQ hs)

/-- **Tangent of `G(y) = Q⁻¹ exp(ψ(y)/Q)` at `1/s`**: `G(y) ≤ 1/s + ℓ_s (y - 1/s)` for `y ≥ 0`. -/
theorem G_tangent {y : ℝ} (hy : 0 ≤ y) :
    (1 / QG) * Real.exp (psiFun y / QG) ≤ 1 / sG + ellS * (y - 1 / sG) := by
  have hs := sG_pos
  have hQ := QG_pos
  have h1 := exp_psi_tangent hy (show (0 : ℝ) ≤ 1 / sG by positivity) one_le_QG
  have h2 : Real.exp (psiFun y / QG) =
      Real.exp (psiFun (1 / sG) / QG) * Real.exp ((psiFun y - psiFun (1 / sG)) / QG) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, exp_psiFun_inv_s]
  have h3 : (1 / QG) * (QG / sG * Real.exp ((psiFun y - psiFun (1 / sG)) / QG)) ≤
      (1 / QG) * (QG / sG * (1 + psiDeriv (1 / sG) * (y - 1 / sG) / QG)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
  have e : (1 / QG) * (QG / sG * (1 + psiDeriv (1 / sG) * (y - 1 / sG) / QG)) =
      1 / sG + ellS * (y - 1 / sG) := by
    unfold ellS
    field_simp
  linarith

end ColoringTriangleFree.OC
