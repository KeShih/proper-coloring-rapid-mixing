import ColoringTriangleFree.PressureEnds

/-!
# Theorem P (pressure bound): the logarithmic estimate (Steps 3 and 4 combined)

`PSetup` collects the `r`-independent hypotheses of the proof of Theorem P for a fixed test
function `f`.  The main result `PSetup.core` is the lower bound

`E[a_v f²] ≥ 𝒮(0) ≥ M ‖f‖² exp(-(P/M + ε C + η/2))`,

where `P = ∑_{i ∈ X} ψ(y_i)` and `η = etaErr …` is the near-convexity error.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Arith

lemma etaErr_nonneg {s ε W₀ Y₀ K C₀ ϰ α : ℝ} (Δ : ℕ) (hs : 0 < s) (hε : 0 < ε)
    (hY₀ : 0 ≤ Y₀) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hϰ : 0 ≤ ϰ) (hα : 0 < α) :
    0 ≤ etaErr s ε W₀ Y₀ K C₀ ϰ α Δ := by
  unfold etaErr
  have hΔ : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ 8 / (s ^ 2 * (Δ : ℝ)) := by positivity
  have h2 : 0 ≤ K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) := by positivity
  have h3 : 0 ≤ (3 / ε + 4 / s + Y₀) * ((2 / s) * (ϰ / α + 2 * α)) := by positivity
  have h4 : 0 ≤ W₀ ^ 2 := sq_nonneg _
  exact mul_nonneg h4 (by linarith)

private lemma exp_neg_two_mul_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) :
    Real.exp (-(2 * θ)) ≤ 1 - θ := by
  have h1 : 1 + 2 * θ ≤ Real.exp (2 * θ) := by linarith [Real.add_one_le_exp (2 * θ)]
  have h2 : Real.exp (-(2 * θ)) * Real.exp (2 * θ) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-(2 * θ)) := Real.exp_pos _
  have h4 : Real.exp (-(2 * θ)) * (1 + 2 * θ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 h3.le).trans_eq h2
  have h5 : (1 : ℝ) ≤ (1 - θ) * (1 + 2 * θ) := by nlinarith
  have h6 : Real.exp (-(2 * θ)) * (1 + 2 * θ) ≤ (1 - θ) * (1 + 2 * θ) := h4.trans h5
  exact le_of_mul_le_mul_right h6 (by linarith)

private lemma core_arith {MZ S0 Sε S1 θ x B : ℝ} (hMZ : 0 ≤ MZ) (hS0 : 0 ≤ S0)
    (h1 : MZ * (1 - θ) ≤ S1) (h2 : S1 ≤ Sε * Real.exp B) (h3 : Sε ≤ (1 + x) * S0)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hx : 0 ≤ x) :
    MZ * Real.exp (-(B + 2 * θ + x)) ≤ S0 := by
  have he : Real.exp (-(B + 2 * θ + x)) =
      Real.exp (-(2 * θ)) * (Real.exp (-B) * Real.exp (-x)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hB : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have hx1 : (1 + x) * Real.exp (-x) ≤ 1 := by
    have h4 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h5 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    exact (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans_eq h5
  have hpos : 0 ≤ Real.exp (-B) * Real.exp (-x) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h6 : MZ * Real.exp (-(2 * θ)) ≤ (1 + x) * S0 * Real.exp B := by
    calc MZ * Real.exp (-(2 * θ)) ≤ MZ * (1 - θ) :=
          mul_le_mul_of_nonneg_left (exp_neg_two_mul_le hθ0 hθ) hMZ
      _ ≤ S1 := h1
      _ ≤ Sε * Real.exp B := h2
      _ ≤ (1 + x) * S0 * Real.exp B := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  rw [he]
  calc MZ * (Real.exp (-(2 * θ)) * (Real.exp (-B) * Real.exp (-x)))
      = (MZ * Real.exp (-(2 * θ))) * (Real.exp (-B) * Real.exp (-x)) := by ring
    _ ≤ ((1 + x) * S0 * Real.exp B) * (Real.exp (-B) * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_right h6 hpos
    _ = S0 * ((1 + x) * Real.exp (-x)) * (Real.exp B * Real.exp (-B)) := by ring
    _ = S0 * ((1 + x) * Real.exp (-x)) := by rw [hB, mul_one]
    _ ≤ S0 * 1 := mul_le_mul_of_nonneg_left hx1 hS0
    _ = S0 := mul_one _

private lemma deriv_arith {P M Z S1v Sv θ ε Y₀ : ℝ} (hP0 : 0 ≤ P) (hM : 0 < M) (hZ : 0 < Z)
    (hε : 0 < ε) (hεθ : ε ≤ θ) (hθ : θ ≤ 1 / 4) (hPM : P ≤ M * (1 + Y₀))
    (h1 : S1v ≤ P / (1 - ε) * Z) (h2 : M * (1 - θ) * Z ≤ Sv) :
    S1v / Sv ≤ P / M + 4 * θ * (1 + Y₀) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le hε hεθ
  have h1θ : 0 < 1 - θ := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have hSv : 0 < Sv := lt_of_lt_of_le (mul_pos (mul_pos hM h1θ) hZ) h2
  rw [div_le_iff₀ hSv]
  have hPZ : 0 ≤ P * Z := mul_nonneg hP0 hZ.le
  have ha : S1v ≤ P * Z / (1 - θ) := by
    have e : P / (1 - ε) * Z = P * Z / (1 - ε) := by ring
    rw [e] at h1
    exact h1.trans (div_le_div_of_nonneg_left hPZ h1θ (by linarith))
  have hb : P * Z / (1 - θ) ≤ P * Z * ((1 + 4 * θ) * (1 - θ)) := by
    rw [div_le_iff₀ h1θ]
    have h3 : (1 : ℝ) ≤ (1 + 4 * θ) * (1 - θ) * (1 - θ) := by
      have hq : θ ^ 2 ≤ θ / 4 := by nlinarith
      have hc : 0 ≤ θ ^ 3 := by positivity
      have e : (1 + 4 * θ) * (1 - θ) * (1 - θ) = 1 + 2 * θ - 7 * θ ^ 2 + 4 * θ ^ 3 := by ring
      rw [e]
      linarith
    calc P * Z = P * Z * 1 := (mul_one _).symm
      _ ≤ P * Z * ((1 + 4 * θ) * (1 - θ) * (1 - θ)) := mul_le_mul_of_nonneg_left h3 hPZ
      _ = _ := by ring
  have hc : P / M * (1 + 4 * θ) * (M * (1 - θ) * Z) = P * Z * ((1 + 4 * θ) * (1 - θ)) := by
    field_simp
  have hPM' : P / M ≤ 1 + Y₀ := by
    rw [div_le_iff₀ hM]; linarith
  have hd : P / M * (1 + 4 * θ) ≤ P / M + 4 * θ * (1 + Y₀) := by nlinarith
  have hd0 : 0 ≤ P / M * (1 + 4 * θ) := mul_nonneg (div_nonneg hP0 hM.le) (by linarith)
  calc S1v ≤ P * Z / (1 - θ) := ha
    _ ≤ P * Z * ((1 + 4 * θ) * (1 - θ)) := hb
    _ = P / M * (1 + 4 * θ) * (M * (1 - θ) * Z) := hc.symm
    _ ≤ P / M * (1 + 4 * θ) * Sv := mul_le_mul_of_nonneg_left h2 hd0
    _ ≤ (P / M + 4 * θ * (1 + Y₀)) * Sv := mul_le_mul_of_nonneg_right hd hSv.le

end Arith

section Core

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The `r`-independent hypotheses of the proof of Theorem P, for a fixed test function `f`. -/
structure PSetup (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Δ : ℕ) (v : V)
    (X : Finset V) (Γ : (V → C) → Finset C) (f : (V → C) → ℝ) (y b : V → ℝ)
    (ℓ : V → V → ℝ) (s Y₀ K C₀ ϰ : ℝ) (Mn : ℕ) : Prop where
  hs : 0 < s
  hY₀ : 0 ≤ Y₀
  hK : 0 ≤ K
  hC₀ : 0 ≤ C₀
  hϰ : 0 ≤ ϰ
  hΔ : 2 ≤ s * (Δ : ℝ)
  hk : X.card ≤ Δ
  hav : ∀ σ ∈ Ω F L, ∀ i ∈ X, s * (Δ : ℝ) ≤ (availCard F L σ i : ℝ)
  hΓinv : ∀ σ ∈ Ω F L, ∀ i ∈ X, ∀ b ∈ avail F L σ i, Γ (recolor σ i b) = Γ σ
  hΓcard : ∀ σ ∈ Ω F L, (Γ σ).card = Mn
  hΓfree : ∀ σ ∈ Ω F L, ∀ c ∈ Γ σ, (∀ i ∈ X, σ i ≠ c) → c ∈ avail F L σ v
  hMk : s * (Δ : ℝ) ≤ (Mn : ℝ) - (X.card : ℝ)
  hy0 : ∀ i ∈ X, 0 ≤ y i
  hyY : ∀ i ∈ X, y i ≤ Y₀
  hydef : ∀ i ∈ X, y i = ∑ j ∈ X, if F.Adj i j then ℓ i j / ((Δ : ℝ) * b j) else 0
  hb : ∀ j ∈ X, 0 < b j
  hℓ : ∀ i ∈ X, ∀ j ∈ X, F.Adj i j → 0 < ℓ i j ∧ ℓ i j ≤ K ∧ ℓ i j * ℓ j i = 1
  hadm : ∀ j ∈ X, finE (Ω F L) (fun σ =>
      if (availCard F L σ j : ℝ) < 1 + b j * (Δ : ℝ) then (f σ) ^ 2 else 0) ≤
    C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * finNormSq (Ω F L) f
  hD : ∑ i ∈ X, finNormSq (Ω F L) (Qv F L i f) ≤ ϰ * (Δ : ℝ) * finNormSq (Ω F L) f
  hZ : 0 < finNormSq (Ω F L) f

variable {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C} {Δ : ℕ} {v : V}
  {X : Finset V} {Γ : (V → C) → Finset C} {f : (V → C) → ℝ} {y b : V → ℝ}
  {ℓ : V → V → ℝ} {s Y₀ K C₀ ϰ : ℝ} {Mn : ℕ}

namespace PSetup

variable (hP : PSetup F L Δ v X Γ f y b ℓ s Y₀ K C₀ ϰ Mn)
include hP

lemma sΔpos : 0 < s * (Δ : ℝ) := by linarith [hP.hΔ]

lemma kΔ : (X.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hP.hk

lemma S_lower {u : V → ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i) :
    s * (Δ : ℝ) * finNormSq (Ω F L) f ≤ pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) :=
  (mul_le_mul_of_nonneg_right hP.hMk hP.hZ.le).trans (S_ge F L X Γ f hu0 hP.hΓcard)

lemma S_pos {u : V → ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i) :
    0 < pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) :=
  lt_of_lt_of_le (mul_pos hP.sΔpos hP.hZ) (hP.S_lower hu0)

lemma ΔZ_le {u : V → ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i) :
    (Δ : ℝ) * finNormSq (Ω F L) f ≤
      (1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  have h4 := mul_le_mul_of_nonneg_left (hP.S_lower hu0) (one_div_pos.mpr hP.hs).le
  have h5 : 1 / s * (s * (Δ : ℝ) * finNormSq (Ω F L) f) = (Δ : ℝ) * finNormSq (Ω F L) f := by
    have := hP.hs.ne'
    field_simp
  linarith

lemma MS_le {u : V → ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i) :
    (Mn : ℝ) * finNormSq (Ω F L) f ≤
      (1 + 1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  have h1 := S_ge F L X Γ f hu0 hP.hΓcard
  have h2 := hP.ΔZ_le hu0
  have h3 : (X.card : ℝ) * finNormSq (Ω F L) f ≤ (Δ : ℝ) * finNormSq (Ω F L) f :=
    mul_le_mul_of_nonneg_right hP.kΔ hP.hZ.le
  nlinarith

/-- The hypotheses at a fixed `r ∈ [ε, 1 - ε]`. -/
lemma tiltHyp {ε α r : ℝ} (hε : 0 < ε) (hα : 0 < α) (hr0 : ε ≤ r) (hr1 : r ≤ 1 - ε) :
    TiltHyp F L Δ X Γ f (fun i => pU (y i) r) (fun i => pW (y i) r) (fun i => pZ (y i) r)
      y b ℓ s ε ((1 + Y₀) / ε) Y₀ K C₀ ϰ α Mn := by
  have hr : 0 < r := lt_of_lt_of_le hε hr0
  have hr1' : r ≤ 1 := by linarith
  have hu0 : ∀ i ∈ X, 0 ≤ pU (y i) r := fun i hi => (pU_pos (hP.hy0 i hi) hr).le
  exact
    { hs := hP.hs
      hε := hε
      hε1 := by linarith
      hα := hα
      hW₀ := div_nonneg (by linarith [hP.hY₀]) hε.le
      hY₀ := hP.hY₀
      hK := hP.hK
      hC₀ := hP.hC₀
      hϰ := hP.hϰ
      hΔ := hP.hΔ
      hk := hP.hk
      hav := hP.hav
      hΓinv := hP.hΓinv
      hΓcard := hP.hΓcard
      hu0 := fun i hi => pU_pos (hP.hy0 i hi) hr
      hu1 := fun i hi => (pU_le (hP.hy0 i hi) hr.le hr1').trans hr1
      hw0 := fun i hi => pW_pos (hP.hy0 i hi) hr
      hwW := fun i hi => by
        have h1 := pW_le (hP.hy0 i hi) hr hr1'
        have h2 : (1 + y i) / r ≤ (1 + Y₀) / ε := by
          rw [div_le_div_iff₀ hr hε]
          have h3 := hP.hyY i hi
          have h4 := hP.hy0 i hi
          nlinarith
        exact h1.trans h2
      hz0 := fun i hi => pZ_pos (hP.hy0 i hi) hr
      hz := fun i hi => pZ_mul (hP.hy0 i hi) r
      hy0 := hP.hy0
      hyY := hP.hyY
      hydef := hP.hydef
      hb := hP.hb
      hℓ := hP.hℓ
      hadm := hP.hadm
      hD := hP.hD
      hZ := hP.hZ
      hS := hP.S_lower hu0
      hMS := hP.MS_le hu0 }

/-- **The logarithmic estimate** (Steps 3 and 4):
`M ‖f‖² exp(-(P/M + ε(4(1+Y₀)² + 2(1+Y₀) + 1/s) + η/2)) ≤ E[a_v f²]`. -/
theorem core {ε α : ℝ} (hε : 0 < ε) (hεY : ε * (1 + Y₀) ≤ 1 / 4) (hα : 0 < α) :
    (Mn : ℝ) * finNormSq (Ω F L) f *
      Real.exp (-((∑ i ∈ X, psiFun (y i)) / (Mn : ℝ) +
        ε * (4 * (1 + Y₀) ^ 2 + 2 * (1 + Y₀) + 1 / s) +
        etaErr s ε ((1 + Y₀) / ε) Y₀ K C₀ ϰ α Δ / 2)) ≤
    finE (Ω F L) (fun σ => (availCard F L σ v : ℝ) * f σ ^ 2) := by
  classical
  have hs := hP.hs
  have hY₀ := hP.hY₀
  have hZ := hP.hZ
  set Z := finNormSq (Ω F L) f with hZ_def
  set θ : ℝ := ε * (1 + Y₀) with hθ_def
  have hεθ : ε ≤ θ := by rw [hθ_def]; nlinarith
  have hθ0 : 0 < θ := lt_of_lt_of_le hε hεθ
  have hε4 : ε ≤ 1 / 4 := hεθ.trans hεY
  set P : ℝ := ∑ i ∈ X, psiFun (y i) with hP_def
  set η : ℝ := etaErr s ε ((1 + Y₀) / ε) Y₀ K C₀ ϰ α Δ with hη_def
  have hη0 : 0 ≤ η := etaErr_nonneg Δ hs hε hY₀ hP.hK hP.hC₀ hP.hϰ hα
  have hkM : (X.card : ℝ) ≤ (Mn : ℝ) := by linarith [hP.hMk, hP.sΔpos]
  have hMpos : (0 : ℝ) < (Mn : ℝ) := by
    have := hP.hMk
    have := hP.sΔpos
    have : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    linarith
  -- the three functions of `r`
  let Sr : ℝ → ℝ := fun r => pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r)) (fun _ _ => 1)
  let S1 : ℝ → ℝ := fun r =>
    pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r)) (tY X (fun i => pW (y i) r))
  let S2 : ℝ → ℝ := fun r => pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r))
    (fun σ c => tY X (fun i => pW (y i) r) σ c ^ 2 +
      ∑ i ∈ X, (-(pW (y i) r * pZ (y i) r)) * tInd i σ c)
  have hunn : ∀ r : ℝ, 0 ≤ r → ∀ i ∈ X, 0 ≤ pU (y i) r :=
    fun r hr i hi => pU_nonneg (hP.hy0 i hi) hr
  have hab : ε < 1 - ε := by linarith
  have hF : ∀ r ∈ Set.Icc ε (1 - ε), HasDerivAt Sr (S1 r) r := fun r hr =>
    hasDerivAt_S F L X Γ f hP.hy0 (lt_of_lt_of_le hε hr.1)
  have hF' : ∀ r ∈ Set.Icc ε (1 - ε), HasDerivAt S1 (S2 r) r := fun r hr =>
    hasDerivAt_S1 F L X Γ f hP.hy0 (lt_of_lt_of_le hε hr.1)
  have hpos : ∀ r ∈ Set.Icc ε (1 - ε), 0 < Sr r := fun r hr =>
    hP.S_pos (hunn r (hε.le.trans hr.1))
  have hconv : ∀ r ∈ Set.Ioo ε (1 - ε), -(η * Sr r ^ 2) ≤ S2 r * Sr r - S1 r ^ 2 := by
    intro r hr
    have hT := hP.tiltHyp hε hα hr.1.le hr.2.le
    have hnc := hT.near_convex
    have hS2 : S2 r = pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r))
          (fun σ c => tY X (fun i => pW (y i) r) σ c ^ 2) -
        ∑ i ∈ X, pZ (y i) r * pW (y i) r *
          pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r)) (tInd i) := by
      show pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r))
        (fun σ c => tY X (fun i => pW (y i) r) σ c ^ 2 +
          ∑ i ∈ X, (-(pW (y i) r * pZ (y i) r)) * tInd i σ c) = _
      rw [pairE_add, pairE_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pairE_smul]
      ring
    rw [hS2]
    show -(η * Sr r ^ 2) ≤ _ * Sr r - S1 r ^ 2
    have e : (pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r))
          (fun σ c => tY X (fun i => pW (y i) r) σ c ^ 2) -
        ∑ i ∈ X, pZ (y i) r * pW (y i) r *
          pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r)) (tInd i)) * Sr r =
        pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r))
          (fun σ c => tY X (fun i => pW (y i) r) σ c ^ 2) * Sr r -
        (∑ i ∈ X, pZ (y i) r * pW (y i) r *
          pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r)) (tInd i)) * Sr r := by ring
    rw [e]
    linarith
  have hgap := log_gap_of_near_convex hab hF hF' hpos hconv
  -- the derivative at `r₁ = 1 - ε`
  have hr1mem : (1 - ε) ∈ Set.Icc ε (1 - ε) := Set.right_mem_Icc.mpr hab.le
  have hT1 := hP.tiltHyp hε hα hab.le le_rfl
  have hS1nn : 0 ≤ S1 (1 - ε) := hT1.pairE_tY_nonneg
  have hpsi0 : ∀ i ∈ X, 0 ≤ psiFun (y i) := fun i hi =>
    le_trans zero_le_one (psiFun_ge_one (hP.hy0 i hi))
  have hP0 : 0 ≤ P := Finset.sum_nonneg hpsi0
  have hPM : P ≤ (Mn : ℝ) * (1 + Y₀) := by
    calc P ≤ ∑ _i ∈ X, (1 + Y₀) := Finset.sum_le_sum fun i hi =>
          (psiFun_le (hP.hy0 i hi)).trans (by linarith [hP.hyY i hi])
      _ = (X.card : ℝ) * (1 + Y₀) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mn : ℝ) * (1 + Y₀) := mul_le_mul_of_nonneg_right hkM (by linarith)
  have hS1le : S1 (1 - ε) ≤ P / (1 - ε) * Z := by
    show pairE (Ω F L) Γ (tM X f (fun i => pU (y i) (1 - ε)))
      (tY X (fun i => pW (y i) (1 - ε))) ≤ _
    rw [hT1.pairE_tY, hP_def, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := pW_le_psi (hP.hy0 i hi) (by linarith : (0 : ℝ) < 1 - ε) (by linarith)
    have h2 := pairE_tInd_le F L X Γ f hT1.u_nonneg hT1.u_le_one i
    have h3 := hT1.ind_nonneg i
    have h4 : 0 ≤ psiFun (y i) / (1 - ε) := div_nonneg (hpsi0 i hi) (by linarith)
    exact mul_le_mul h1 h2 h3 h4
  have hSr1 : (Mn : ℝ) * (1 - θ) * Z ≤ Sr (1 - ε) := by
    have h1 := S_ge_top F L X Γ f (u := fun i => pU (y i) (1 - ε)) (d := θ)
      (hunn (1 - ε) (by linarith))
      (fun i hi => (pU_le (hP.hy0 i hi) (by linarith) (by linarith)).trans (by linarith))
      hθ0.le
      (fun i hi => by
        have h2 := one_sub_pU_le (hP.hy0 i hi) (by linarith : (0 : ℝ) ≤ 1 - ε) (by linarith)
        have h3 : (1 - (1 - ε)) * (1 + y i) ≤ ε * (1 + Y₀) := by
          have := hP.hyY i hi
          have e : (1 - (1 - ε)) * (1 + y i) = ε * (1 + y i) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (by linarith) hε.le
        linarith)
      hP.hΓcard
    have h4 : (Mn : ℝ) * (1 - θ) * Z ≤ ((Mn : ℝ) - θ * (X.card : ℝ)) * Z := by
      refine mul_le_mul_of_nonneg_right ?_ hZ.le
      nlinarith
    exact h4.trans h1
  have hderiv : S1 (1 - ε) / Sr (1 - ε) ≤ P / (Mn : ℝ) + 4 * θ * (1 + Y₀) :=
    deriv_arith hP0 hMpos hZ hε hεθ hεY hPM hS1le hSr1
  have hSr1pos : 0 < Sr (1 - ε) := hpos _ hr1mem
  have hratio0 : 0 ≤ S1 (1 - ε) / Sr (1 - ε) := div_nonneg hS1nn hSr1pos.le
  -- the gap in exponential form
  set B : ℝ := P / (Mn : ℝ) + 4 * θ * (1 + Y₀) + η / 2 with hB_def
  have hgapB : Real.log (Sr (1 - ε)) - Real.log (Sr ε) ≤ B := by
    have hlen0 : 0 ≤ 1 - ε - ε := by linarith
    have hlen1 : 1 - ε - ε ≤ 1 := by linarith
    have h1 : (1 - ε - ε) * (S1 (1 - ε) / Sr (1 - ε)) ≤ S1 (1 - ε) / Sr (1 - ε) :=
      mul_le_of_le_one_left hratio0 hlen1
    have h2 : η * (1 - ε - ε) ^ 2 / 2 ≤ η / 2 := by
      have h3 : (1 - ε - ε) ^ 2 ≤ 1 := pow_le_one₀ hlen0 hlen1
      have := mul_le_mul_of_nonneg_left h3 hη0
      linarith
    linarith
  have hSεpos : 0 < Sr ε := hpos _ (Set.left_mem_Icc.mpr hab.le)
  have hexpB : Sr (1 - ε) ≤ Sr ε * Real.exp B := by
    have h1 : Real.log (Sr (1 - ε)) ≤ Real.log (Sr ε) + B := by linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_add, Real.exp_log hSr1pos, Real.exp_log hSεpos] at h2
    exact h2
  -- the lower endpoint
  have hS0pos : 0 < Sr 0 := hP.S_pos (hunn 0 le_rfl)
  have hSε : Sr ε ≤ (1 + ε / s) * Sr 0 := by
    have h1 := S_le_bot F L X Γ f (u := fun i => pU (y i) ε) (u₀ := fun i => pU (y i) 0)
      (d := ε) (hunn ε hε.le)
      (fun i hi => (pU_le (hP.hy0 i hi) hε.le (by linarith)).trans (by linarith))
      hε.le (fun i hi => pU_le (hP.hy0 i hi) hε.le (by linarith))
      (fun i _ => pU_zero (y i))
    have h2 : (X.card : ℝ) * Z ≤ (1 / s) * Sr 0 :=
      (mul_le_mul_of_nonneg_right hP.kΔ hZ.le).trans (hP.ΔZ_le (hunn 0 le_rfl))
    have h3 : ε * (X.card : ℝ) * Z ≤ ε * ((1 / s) * Sr 0) := by
      have := mul_le_mul_of_nonneg_left h2 hε.le
      linarith
    have e : (1 + ε / s) * Sr 0 = Sr 0 + ε * ((1 / s) * Sr 0) := by ring
    rw [e]
    linarith
  have hS0le : Sr 0 ≤ finE (Ω F L) (fun σ => (availCard F L σ v : ℝ) * f σ ^ 2) :=
    S_zero_le F L X Γ f (fun i _ => pU_zero (y i)) v hP.hΓfree
  have hfinal := core_arith (MZ := (Mn : ℝ) * Z) (S0 := Sr 0) (Sε := Sr ε)
    (S1 := Sr (1 - ε)) (θ := θ) (x := ε / s) (B := B)
    (mul_nonneg hMpos.le hZ.le) hS0pos.le
    (by
      have e : (Mn : ℝ) * Z * (1 - θ) = (Mn : ℝ) * (1 - θ) * Z := by ring
      rw [e]; exact hSr1)
    hexpB hSε hθ0.le (by linarith) (div_pos hε hs).le
  have hexpeq : P / (Mn : ℝ) + ε * (4 * (1 + Y₀) ^ 2 + 2 * (1 + Y₀) + 1 / s) + η / 2 =
      B + 2 * θ + ε / s := by
    rw [hB_def, hθ_def]
    ring
  rw [hexpeq]
  exact hfinal.trans hS0le

end PSetup

end Core

end ColoringTriangleFree
