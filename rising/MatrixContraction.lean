import MatrixHeating

/-!
# The contraction coefficient of an affinely heated matrix

Work with the quarter of a logarithmic cross ratio. On an anchored
matrix the range of each pair of log rows contains zero. This is exactly
the hypothesis needed by the interval comparison.
-/

open Finset
namespace Rising.MatrixHeat
noncomputable section

private theorem tanh_deriv (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hfun : Real.tanh = (fun z : ℝ => Real.sinh z / Real.cosh z) :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hne := (Real.cosh_pos x).ne'
  have he : 1 - (Real.sinh x / Real.cosh x)^2 =
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 := by
    field_simp
  rw [he]
  exact h

private lemma tanh_slope {x y : ℝ} (hxy : x ≤ y) :
    ∃ c ∈ Set.Icc x y, Real.tanh y - Real.tanh x = (1 - Real.tanh c ^ 2) * (y - x) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · exact ⟨_,Set.left_mem_Icc.mpr le_rfl,by simp⟩
  have hc : Continuous Real.tanh := continuous_iff_continuousAt.mpr
    fun z => (tanh_deriv z).continuousAt
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope Real.tanh
    (fun t => 1 - Real.tanh t ^ 2) hlt hc.continuousOn fun t _ => tanh_deriv t
  exact ⟨c,Set.Ioo_subset_Icc_self hc',((eq_div_iff (sub_pos.mpr hlt).ne').mp he).symm⟩

lemma tanh_mono : Monotone Real.tanh := by
  intro x y hxy
  obtain ⟨c,_,he⟩ := tanh_slope hxy
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr (Real.tanh_sq_lt_one c).le)
    (sub_nonneg.mpr hxy) : 0 ≤ Real.tanh y - Real.tanh x)

lemma tanh_contract {x y z Θ : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx : 0 ≤ x) (hxy : y ≤ (1-z)*x) (hΘ : Real.tanh x ≤ Θ) (hΘ1 : Θ ≤ 1) :
    Real.tanh y ≤ (1 - (1-Θ^2)*z)*Real.tanh x := by
  have hle : y ≤ x := hxy.trans (mul_le_of_le_one_left hx (sub_le_self _ hz))
  have h₀ : 0 ≤ Real.tanh x := by simpa using tanh_mono hx
  have ht : Real.tanh x ≤ x := by
    obtain ⟨t,_,he⟩ := tanh_slope hx
    rw [Real.tanh_zero,sub_zero,sub_zero] at he
    nlinarith [mul_nonneg (sq_nonneg (Real.tanh t)) hx]
  obtain ⟨c,hc,he⟩ := tanh_slope hle
  have hp : 0 ≤ Real.tanh c := by simpa using tanh_mono (hy.trans hc.1)
  have hu : Real.tanh c ≤ Θ := (tanh_mono hc.2).trans hΘ
  have hΘ0 := h₀.trans hΘ
  have hs : 0 ≤ 1 - Θ^2 := by nlinarith
  have he1 : 1-Θ^2 ≤ 1-Real.tanh c^2 := by nlinarith
  have he2 : z*Real.tanh x ≤ x-y := by nlinarith [mul_le_mul_of_nonneg_left ht hz]
  have he3 := mul_le_mul he1 he2 (mul_nonneg hz h₀) (hs.trans he1)
  linarith only [he3,he]

def logRatio {I J : Type*} (M : I → J → ℝ) (i k : I) (j : J) :=
  Real.log (M i j / M k j)

def diameter {I J : Type*} (M : I → J → ℝ) (D : ℝ) : Prop :=
  ∀ i k j l, logRatio M i k j - logRatio M i k l ≤ D

def warm {I J : Type*} (M : I → J → ℝ) (t c : ℝ) (i : I) (j : J) :=
  (1-t)*M i j+t*c

theorem diameter_warm {I J : Type*} (M : I → J → ℝ) (j₀ : J)
    (h0 : ∀ i k, M i j₀ = M k j₀) (hM : ∀ i j, 0 < M i j ∧ M i j ≤ 1)
    {t c D : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hD : diameter M D) : diameter (warm M t c) ((1-c*t)*D) := by
  intro i k j l
  let X := logRatio M i k
  have hx : X j₀ = 0 := by
    unfold X logRatio
    rw [h0 i k, div_self (hM k j₀).1.ne', Real.log_one]
  have hxy : max 0 (X j) - min 0 (X l) ≤ D := by
    have h₁ := hD i k j l
    have h₂ := hD i k j₀ l
    have h₃ := hD i k j j₀
    have h₄ := hD i k j₀ j₀
    unfold X at *
    rw [hx] at h₂ h₃ h₄
    rcases max_choice 0 (logRatio M i k j) with hm|hm <;>
      rcases min_choice 0 (logRatio M i k l) with hn|hn <;> rw [hm,hn] <;> assumption
  have hu := (log_interval (hM i j).1 (hM i j).2 (hM k j).1 (hM k j).2
    hc hc1 ht ht1 (min_le_left 0 (X j)) (le_max_left 0 (X j))
    ⟨min_le_right _ _, le_max_right _ _⟩).2
  have hl := (log_interval (hM i l).1 (hM i l).2 (hM k l).1 (hM k l).2
    hc hc1 ht ht1 (min_le_left 0 (X l)) (le_max_left 0 (X l))
    ⟨min_le_right _ _, le_max_right _ _⟩).1
  have hz : 0 ≤ 1-c*t := sub_nonneg.mpr ((mul_le_of_le_one_right hc.le ht1).trans hc1)
  refine (sub_le_sub hu hl).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hxy hz

/-- Every heated cross ratio obeys the same strict decay, with one
coefficient for all the edges. This bound can be maximized over the
two row labels and two column labels independently. -/
theorem cross_ratio_contract {I J : Type*} (M : I → J → ℝ) (j₀ : J)
    (h0 : ∀ i k, M i j₀ = M k j₀) (hM : ∀ i j, 0 < M i j ∧ M i j ≤ 1)
    {t c D Θ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hD : diameter M D) (hD0 : 0 ≤ D) (hΘ : Real.tanh (D/4) ≤ Θ) (hΘ1 : Θ ≤ 1)
    (i k : I) (j l : J) :
    Real.tanh ((logRatio (warm M t c) i k j - logRatio (warm M t c) i k l)/4)
      ≤ (1 - (1-Θ^2)*(c*t))*Real.tanh (D/4) := by
  have hb := diameter_warm M j₀ h0 hM hc hc1 ht ht1 hD i k j l
  have hz := (mul_le_of_le_one_right hc.le ht1).trans hc1
  have hn := mul_nonneg (sub_nonneg.mpr hz) hD0
  apply le_trans (tanh_mono (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 4)))
  exact tanh_contract (div_nonneg hn (by norm_num)) (mul_nonneg hc.le ht)
    (div_nonneg hD0 (by norm_num)) (by apply le_of_eq; ring) hΘ hΘ1

end
end Rising.MatrixHeat

