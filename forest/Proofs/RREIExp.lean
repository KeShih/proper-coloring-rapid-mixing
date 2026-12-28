import Proofs.RREIMom
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The exponential moment bound. The budget of each free site is its second moment
under the law from which the exposure started. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR.EI

open Forest.Low (op redraw_nn redraw_row redraw_bal)

variable {n q : ℕ} {W : Weight n q}

theorem sq_le_kl {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) (hM : 1 ≤ M) :
    (x - 1)^2 ≤ 2 * M * (xlog x - x + 1) := by
  unfold xlog
  rcases hx.eq_or_lt with h0 | h0
  · subst h0; norm_num; linarith
  rcases le_total x 1 with h1 | h1
  · have h2 : Real.log x⁻¹ ≤ (x⁻¹ - x)/2 := by
      have h3 : 0 ≤ Real.log x⁻¹ := Real.log_nonneg (by rw [← one_div]; exact (one_le_div h0).mpr h1)
      have h4 := Real.self_le_sinh_iff.mpr h3
      rwa [Real.sinh_log (inv_pos.mpr h0), inv_inv] at h4
    rw [Real.log_inv] at h2
    have h5 : x * -Real.log x ≤ x * ((x⁻¹ - x)/2) := mul_le_mul_of_nonneg_left h2 hx
    have h6 : x * ((x⁻¹ - x)/2) = (1 - x^2)/2 := by field_simp
    have h7 : (x-1)^2/2 ≤ x * Real.log x - x + 1 := by nlinarith
    nlinarith [sq_nonneg (x-1)]
  · have h2 := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr h1)
    rw [show 1 + (x-1) = x by ring, show x - 1 + 2 = x + 1 by ring] at h2
    have h3 : x * (2 * (x-1) / (x+1)) ≤ x * Real.log x := mul_le_mul_of_nonneg_left h2 hx
    have h4 : x * (2 * (x-1) / (x+1)) - x + 1 = (x-1)^2/(x+1) := by field_simp; ring
    have h5 : (x-1)^2/(x+1) ≤ x * Real.log x - x + 1 := by linarith
    have h6 : (x-1)^2 ≤ (x * Real.log x - x + 1) * (x+1) := (div_le_iff₀ (by linarith)).mp h5
    have h7 : 0 ≤ x * Real.log x - x + 1 := le_trans (by positivity) h5
    nlinarith

section
variable {J : Fin n → Fin n → ℝ} {T K b L : ℝ} (h : Local W J T K b L)
include h

/-- The total cost of revealing one site, summed over the free sites. -/
theorem quad (hT : 1 ≤ T) {V : Finset (Fin n)} {y : Coloring n q} (hy : 0 < W y)
    (v r : Fin n → Fin q → ℝ) {M : ℝ} (hM : 1 ≤ M)
    (h1 : ∀ i ∈ V, av W V (fun z => r i (z i)) y = 1)
    (h2 : ∀ i ∈ V, ∀ z, 0 < W z → agreeOff V y z → 0 ≤ r i (z i) ∧ r i (z i) ≤ M) :
    ∑ i ∈ V, (av W V (fun z => (r i (z i) - 1) *
        (∑ j ∈ V, v j (z j) - av W V (fun z => ∑ j ∈ V, v j (z j)) y)) y -
          av W V (fun z => xlog (r i (z i))) y) ≤
      M * T^2 / 2 * ∑ i ∈ V, av W V (fun z => (v i (z i))^2) y := by
  set m := av W V (fun z => ∑ j ∈ V, v j (z j)) y with hm
  set X : Weight n q := fun z => ∑ j ∈ V, v j (z j) - m with hX
  set G : Weight n q := fun z => ∑ i ∈ V, (r i (z i) - 1) with hG
  have hP : 0 < M * T := by positivity
  have hs1 : ∀ i ∈ V, av W V (fun z => r i (z i) - 1) y = 0 := fun i hi => by
    rw [av_sub, h1 i hi, av_one h.nn V hy, sub_self]
  have hs : av W V G y = 0 := by
    rw [hG, av_sum]; exact sum_eq_zero hs1
  have vX : av W V (fun z => (X z)^2) y ≤ T * ∑ i ∈ V, av W V (fun z => (v i (z i))^2) y :=
    si_av h (by linarith) hy v
  have vG : av W V (fun z => (G z)^2) y ≤
      T * ∑ i ∈ V, av W V (fun z => (r i (z i) - 1)^2) y := by
    have := si_av h (by linarith) (V := V) hy (fun i a => r i a - 1)
    change av W V (fun z => (G z - av W V G y)^2) y ≤ _ at this
    simpa only [hs, sub_zero] using this
  have hD : ∀ i ∈ V, av W V (fun z => (r i (z i) - 1)^2) y ≤
      2 * M * av W V (fun z => xlog (r i (z i))) y := by
    intro i hi
    have e : av W V (fun z => xlog (r i (z i)) - (r i (z i) - 1)) y =
        av W V (fun z => xlog (r i (z i))) y := by rw [av_sub, hs1 i hi, sub_zero]
    rw [← e, ← av_smul]
    refine av_mono h.nn fun z hz hyz => ?_
    have := sq_le_kl (h2 i hi z hz hyz).1 (h2 i hi z hz hyz).2 hM
    linarith
  have hGX : ∑ i ∈ V, av W V (fun z => (r i (z i) - 1) * X z) y ≤
      M*T/2 * av W V (fun z => (X z)^2) y + 1/(2*(M*T)) * av W V (fun z => (G z)^2) y := by
    rw [← av_sum, ← av_smul, ← av_smul, ← av_add]
    refine av_mono h.nn fun z _ _ => ?_
    rw [← sum_mul]
    change G z * X z ≤ _
    have e : M*T/2 * X z^2 + 1/(2*(M*T)) * G z^2 - G z * X z =
        (M*T*X z - G z)^2 / (2*(M*T)) := by field_simp; ring
    have : 0 ≤ (M*T*X z - G z)^2 / (2*(M*T)) := by positivity
    linarith
  have hDs : av W V (fun z => (G z)^2) y ≤
      2 * (M * T) * ∑ i ∈ V, av W V (fun z => xlog (r i (z i))) y := by
    refine vG.trans ?_
    calc T * ∑ i ∈ V, av W V (fun z => (r i (z i) - 1)^2) y
        ≤ T * ∑ i ∈ V, 2 * M * av W V (fun z => xlog (r i (z i))) y :=
          mul_le_mul_of_nonneg_left (sum_le_sum hD) (by linarith)
      _ = _ := by rw [← mul_sum]; ring
  rw [sum_sub_distrib]
  have a1 : M*T/2 * av W V (fun z => (X z)^2) y ≤
      M*T/2 * (T * ∑ i ∈ V, av W V (fun z => (v i (z i))^2) y) :=
    mul_le_mul_of_nonneg_left vX (by positivity)
  have a2 : 1/(2*(M*T)) * av W V (fun z => (G z)^2) y ≤
      ∑ i ∈ V, av W V (fun z => xlog (r i (z i))) y := by
    refine (mul_le_mul_of_nonneg_left hDs (by positivity)).trans_eq ?_
    field_simp
  have a3 : M*T/2 * (T * ∑ i ∈ V, av W V (fun z => (v i (z i))^2) y) =
      M * T^2 / 2 * ∑ i ∈ V, av W V (fun z => (v i (z i))^2) y := by ring
  linarith

/-- Exponential moments. -/
theorem expm (hT : 1 ≤ T) (hK : 1 ≤ K) {U : Finset (Fin n)} {x : Coloring n q} (hx : 0 < W x)
    {u : Fin n → Fin q → ℝ} (hu : ∀ i a, |u i a| ≤ 1) (V : Finset (Fin n)) :
    V ⊆ U → ∀ y, 0 < W y → agreeOff U x y →
    Real.log (av W V (fun z => Real.exp (∑ i ∈ U, u i (z i))) y) ≤
      av W V (fun z => ∑ i ∈ U, u i (z i)) y +
        Real.exp 2 * K^2 * T^2 / 2 * ∑ i ∈ V, av W U (fun z => (u i (z i))^2) x := by
  induction V using Finset.strongInduction with
  | H V ih =>
  intro hVU y hy hxy
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [av_empty _ hy, av_empty _ hy, Real.log_exp, sum_empty, mul_zero, add_zero]
  set H : Weight n q := fun z => ∑ i ∈ U, u i (z i) with hH
  set M : Weight n q := fun z => Real.exp (H z) with hMdef
  set c := Real.exp 2 * K^2 * T^2 / 2 with hc
  set β : Fin n → ℝ := fun i => av W U (fun z => (u i (z i))^2) x with hβ
  set Z := av W V M y with hZ
  set m := av W V H y with hm
  have hM0 : ∀ z, 0 ≤ M z := fun z => (Real.exp_pos _).le
  have hZ0 : 0 < Z := av_pos h.nn hM0 hy (agree_refl _ _) (Real.exp_pos _)
  let r : Fin n → Fin q → ℝ := fun i a => av W (V.erase i) M (update y i a) / Z
  have hr : ∀ i z, agreeOff V y z → r i (z i) = av W (V.erase i) M z / Z := by
    intro i z hz; simp only [r]; rw [← av_site W i M hz]
  have hrpos : ∀ i z, 0 < W z → agreeOff V y z → 0 < r i (z i) := by
    intro i z hz hyz
    rw [hr i z hyz]
    exact div_pos (av_pos h.nn hM0 hz (agree_refl _ _) (Real.exp_pos _)) hZ0
  have h1 : ∀ i ∈ V, av W V (fun z => r i (z i)) y = 1 := by
    intro i _
    have : av W V (fun z => r i (z i)) y = av W V (fun z => Z⁻¹ * av W (V.erase i) M z) y :=
      av_congr_fun h.nn fun z _ hyz => by rw [hr i z hyz]; ring
    rw [this, av_smul, av_av h.nn (erase_subset i V), ← hZ, inv_mul_cancel₀ hZ0.ne']
  have hMtilt : ∀ i, ∀ w w', agreeOff {i} w w' → M w' ≤ Real.exp 2 * M w := by
    intro i w w' hww
    simp only [M, H]
    rw [← Real.exp_add, Real.exp_le_exp]
    have e : ∀ j ∈ U, j ≠ i → u j (w' j) = u j (w j) := fun j _ hj => by
      rw [hww j (by simpa using hj)]
    by_cases hi : i ∈ U
    · rw [← add_sum_erase _ _ hi, ← add_sum_erase _ (fun i => u i (w i)) hi,
        sum_congr rfl fun j hj => e j (mem_of_mem_erase hj) (ne_of_mem_erase hj)]
      have := abs_le.mp (hu i (w i))
      have := abs_le.mp (hu i (w' i))
      linarith
    · rw [sum_congr rfl fun j hj => e j hj fun hji => hi (hji ▸ hj)]
      linarith
  have he2 : (1:ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have h2 : ∀ i ∈ V, ∀ z, 0 < W z → agreeOff V y z →
      0 ≤ r i (z i) ∧ r i (z i) ≤ Real.exp 2 * K := by
    intro i hi z hz hyz
    refine ⟨(hrpos i z hz hyz).le, ?_⟩
    rw [hr i z hyz, div_le_iff₀ hZ0]
    exact tilt h hy hz hyz hi hM0 (hMtilt i)
  -- the centered energy only sees the free sites
  have hX : ∀ z, agreeOff V y z → H z - m =
      ∑ j ∈ V, u j (z j) - av W V (fun z => ∑ j ∈ V, u j (z j)) y := by
    have e : ∀ z, agreeOff V y z → H z = ∑ j ∈ V, u j (z j) + ∑ j ∈ U \ V, u j (y j) := by
      intro z hz
      simp only [H]
      rw [← sum_sdiff hVU, add_comm]
      congr 1
      exact sum_congr rfl fun j hj => by rw [hz j (mem_sdiff.mp hj).2]
    intro z hz
    have : m = av W V (fun z => ∑ j ∈ V, u j (z j)) y + ∑ j ∈ U \ V, u j (y j) := by
      rw [hm, av_congr_fun h.nn (g := fun z => ∑ j ∈ V, u j (z j) + ∑ j ∈ U \ V, u j (y j))
        fun z _ hz => e z hz, av_add, av_one h.nn V hy]
    rw [e z hz, this]; ring
  have hq := quad h hT hy u r (one_le_mul_of_one_le_of_one_le he2 hK) h1 h2
  have hstep : ∀ i ∈ V, Real.log Z - m - c * ∑ j ∈ V.erase i, β j ≤
      av W V (fun z => (r i (z i) - 1) *
        (∑ j ∈ V, u j (z j) - av W V (fun z => ∑ j ∈ V, u j (z j)) y)) y -
          av W V (fun z => xlog (r i (z i))) y := by
    intro i hi
    have e1 : av W V (fun z => (r i (z i) - 1) *
        (∑ j ∈ V, u j (z j) - av W V (fun z => ∑ j ∈ V, u j (z j)) y)) y =
        av W V (fun z => r i (z i) * H z) y - m := by
      rw [av_congr_fun h.nn (g := fun z => r i (z i) * H z - (m * r i (z i) + (H z - m)))
        fun z _ hz => by rw [← hX z hz]; ring]
      rw [av_sub, av_add, av_smul, h1 i hi, av_sub, av_one h.nn V hy, ← hm]
      ring
    rw [e1, ← av_pull h.nn (erase_subset i V) (g := fun w => r i (w i))
      (fun a b hab => site_ext (r i) hab)]
    set B := c * ∑ j ∈ V.erase i, β j with hB
    have e2 : av W V (fun z => Real.log Z * r i (z i) + xlog (r i (z i))) y ≤
        av W V (fun z => r i (z i) * av W (V.erase i) H z + B * r i (z i)) y := by
      refine av_mono h.nn fun z hz hyz => ?_
      have h3 := ih (V.erase i) (erase_ssubset hi) ((erase_subset i V).trans hVU) z hz
        (agree_trans hxy (agree_mono hVU hyz))
      have hp := hrpos i z hz hyz
      have h4 : av W (V.erase i) M z = Z * r i (z i) := by
        rw [hr i z hyz]; field_simp
      change Real.log (av W (V.erase i) M z) ≤ av W (V.erase i) H z + B at h3
      rw [h4, Real.log_mul hZ0.ne' hp.ne'] at h3
      have := mul_le_mul_of_nonneg_left h3 hp.le
      unfold xlog
      linarith
    rw [av_add, av_add, av_smul, av_smul, h1 i hi] at e2
    linarith
  have hvar : ∑ i ∈ V, av W V (fun z => (u i (z i))^2) y ≤ K * ∑ i ∈ V, β i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi =>
      dom_av h hVU hx hy hxy hi (φ := fun a => (u i a)^2) fun a => sq_nonneg _
  have hsum : ∑ i ∈ V, (av W V (fun z => (r i (z i) - 1) *
        (∑ j ∈ V, u j (z j) - av W V (fun z => ∑ j ∈ V, u j (z j)) y)) y -
          av W V (fun z => xlog (r i (z i))) y) ≤ ∑ i ∈ V, c * β i := by
    refine hq.trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hvar (by positivity)).trans_eq ?_
    rw [hc]; ring
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le hne hsum
  have h5 := (hstep i hi).trans hle
  rw [← add_sum_erase _ _ hi, mul_add]
  linarith

end

end Forest.RR.EI
