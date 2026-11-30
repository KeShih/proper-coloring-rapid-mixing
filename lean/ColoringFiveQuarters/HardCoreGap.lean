import ColoringFiveQuarters.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Uniform Hard-Core Spectral Gap via Field Dynamics (Lemma 2.3)

This file formalizes Lemma 2.3 of the paper:
- `thetaParam`: the uniform gap constant `(3 / 4) * 20 ^ (-(1 + C))`.
- `hardCore_subcritical_gap` (Step 1): subcritical spectral gap `3/4` when `0 < λ_v ≤ 1 / (4Δ)`.
- `hardCore_field_dynamics_gap` (Lemma 2.3): field-dynamics spectral gap `thetaParam C` from
  complete `C`-spectral independence when `0 < λ_v < 5 / Δ`.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

/-- Uniform hard-core spectral gap constant `θ(C) = (3/4) * 20^{-(1 + C)}`. -/
noncomputable def thetaParam (C : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (20 : ℝ) ^ (-(1 + C))

/-! ### Section 1: Basic Hard-Core Measure Properties -/

section HardCoreBasic

variable {U : Type*} [Fintype U] [DecidableEq U]

lemma mem_indepSets_iff (H : SimpleGraph U) [DecidableRel H.Adj] (I : Finset U) :
    I ∈ indepSets H ↔ IsIndep H I := by
  simp [indepSets]

lemma indepSets_subset {H : SimpleGraph U} [DecidableRel H.Adj] {I J : Finset U}
    (hI : I ∈ indepSets H) (hJI : J ⊆ I) : J ∈ indepSets H := by
  rw [mem_indepSets_iff] at hI ⊢
  intro u hu v hv
  exact hI u (hJI hu) v (hJI hv)

lemma indepSets_erase {H : SimpleGraph U} [DecidableRel H.Adj] {I : Finset U}
    (hI : I ∈ indepSets H) (v : U) : I.erase v ∈ indepSets H :=
  indepSets_subset hI (Finset.erase_subset v I)

lemma indepSets_insert {H : SimpleGraph U} [DecidableRel H.Adj] {I : Finset U} {v : U}
    (hI : I ∈ indepSets H) (hubl : hcUnblocked H I v) : insert v I ∈ indepSets H := by
  rw [mem_indepSets_iff] at hI ⊢
  intro u hu w hw
  rcases Finset.mem_insert.mp hu with rfl | hu' <;>
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · exact H.loopless.irrefl _
  · exact hubl w hw'
  · exact fun hadj => hubl u hu' hadj.symm
  · exact hI u hu' w hw'

lemma singleton_mem_indepSets (H : SimpleGraph U) [DecidableRel H.Adj] (v : U) :
    ({v} : Finset U) ∈ indepSets H := by
  rw [mem_indepSets_iff]
  intro u hu w hw
  rw [Finset.mem_singleton] at hu hw
  subst hu; subst hw
  exact H.loopless.irrefl _

lemma hcUnblocked_erase {H : SimpleGraph U} [DecidableRel H.Adj] {I : Finset U}
    (hI : I ∈ indepSets H) {v : U} (hv : v ∈ I) : hcUnblocked H (I.erase v) v := by
  rw [mem_indepSets_iff] at hI
  intro u hu
  exact hI v hv u (Finset.mem_of_mem_erase hu)

omit [Fintype U] [DecidableEq U] in
lemma hcWeight_pos {lam : U → ℝ} (hlam : ∀ v, 0 < lam v) (I : Finset U) :
    0 < hcWeight lam I :=
  Finset.prod_pos fun v _ => hlam v

omit [Fintype U] in
lemma hcWeight_insert {lam : U → ℝ} {I : Finset U} {v : U} (hv : v ∉ I) :
    hcWeight lam (insert v I) = lam v * hcWeight lam I := by
  simp [hcWeight, Finset.prod_insert hv]

lemma hcProb_pos (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (I : Finset U) :
    0 < hcProb H lam I :=
  div_pos (hcWeight_pos hlam I) (hcZ_pos H hlam)

lemma hcProb_nonneg (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (I : Finset U) :
    0 ≤ hcProb H lam I :=
  (hcProb_pos H hlam I).le

lemma hcProb_insert (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    {I : Finset U} {v : U} (hv : v ∉ I) :
    hcProb H lam (insert v I) = lam v * hcProb H lam I := by
  unfold hcProb
  rw [hcWeight_insert hv, mul_div_assoc]

lemma sum_hcProb (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) :
    ∑ I ∈ indepSets H, hcProb H lam I = 1 := by
  unfold hcProb
  rw [← Finset.sum_div]
  exact div_self (hcZ_pos H hlam).ne'

lemma hcE_const (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (c : ℝ) :
    hcE H lam (fun _ => c) = c := by
  unfold hcE
  rw [← Finset.sum_mul, sum_hcProb H hlam, one_mul]

lemma hcE_add (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (f g : Finset U → ℝ) :
    hcE H lam (fun I => f I + g I) = hcE H lam f + hcE H lam g := by
  unfold hcE
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma hcE_sub (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (f g : Finset U → ℝ) :
    hcE H lam (fun I => f I - g I) = hcE H lam f - hcE H lam g := by
  unfold hcE
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma hcE_smul (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (c : ℝ) (f : Finset U → ℝ) :
    hcE H lam (fun I => c * f I) = c * hcE H lam f := by
  unfold hcE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => by ring

lemma hcE_nonneg (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {f : Finset U → ℝ} (hf : ∀ I ∈ indepSets H, 0 ≤ f I) :
    0 ≤ hcE H lam f :=
  Finset.sum_nonneg fun I hI => mul_nonneg (hcProb_nonneg H hlam I) (hf I hI)

lemma hcE_congr (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    {f g : Finset U → ℝ} (hfg : ∀ I ∈ indepSets H, f I = g I) :
    hcE H lam f = hcE H lam g :=
  Finset.sum_congr rfl fun I hI => by rw [hfg I hI]

lemma hcE_sum {ι : Type*} (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (s : Finset ι) (f : ι → Finset U → ℝ) :
    hcE H lam (fun I => ∑ i ∈ s, f i I) = ∑ i ∈ s, hcE H lam (f i) := by
  unfold hcE
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Inner product on `L²(indepSets H, ν)`. -/
noncomputable def hcInner (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (f g : Finset U → ℝ) : ℝ :=
  hcE H lam (fun I => f I * g I)

/-- Squared `L²(indepSets H, ν)` norm. -/
noncomputable def hcNormSq (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (f : Finset U → ℝ) : ℝ :=
  hcInner H lam f f

lemma hcInner_comm (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (f g : Finset U → ℝ) :
    hcInner H lam f g = hcInner H lam g f := by
  unfold hcInner
  exact hcE_congr H lam fun I _ => mul_comm _ _

lemma hcNormSq_nonneg (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (f : Finset U → ℝ) :
    0 ≤ hcNormSq H lam f :=
  hcE_nonneg H hlam fun _ _ => mul_self_nonneg _

lemma hcVar_nonneg (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (f : Finset U → ℝ) :
    0 ≤ hcVar H lam f :=
  hcE_nonneg H hlam fun _ _ => sq_nonneg _

lemma hcVar_eq_sub_sq (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (f : Finset U → ℝ) :
    hcVar H lam f = hcE H lam (fun I => f I ^ 2) - (hcE H lam f) ^ 2 := by
  unfold hcVar
  have h1 : (fun I => (f I - hcE H lam f) ^ 2) =
      (fun I => f I ^ 2 - (2 * hcE H lam f) * f I + (hcE H lam f) ^ 2) := by
    ext I; ring
  rw [h1, hcE_add, hcE_sub, hcE_smul, hcE_const H hlam]
  ring

/-- Cauchy-Schwarz for `hcInner`. -/
lemma hcInner_sq_le (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (f g : Finset U → ℝ) :
    (hcInner H lam f g) ^ 2 ≤ hcNormSq H lam f * hcNormSq H lam g := by
  have hquad : ∀ t : ℝ,
      0 ≤ hcNormSq H lam f + 2 * t * hcInner H lam f g + t ^ 2 * hcNormSq H lam g := by
    intro t
    have hnn : 0 ≤ hcNormSq H lam (fun I => f I + t * g I) := hcNormSq_nonneg H hlam _
    have hexp : hcNormSq H lam (fun I => f I + t * g I) =
        hcNormSq H lam f + 2 * t * hcInner H lam f g + t ^ 2 * hcNormSq H lam g := by
      unfold hcNormSq hcInner
      have hfun : (fun I => (f I + t * g I) * (f I + t * g I)) =
          (fun I => f I * f I + (2 * t) * (f I * g I) + (t ^ 2) * (g I * g I)) := by
        ext I; ring
      rw [hfun, hcE_add, hcE_add, hcE_smul, hcE_smul]
    linarith
  by_cases hg : hcNormSq H lam g = 0
  · rw [hg, mul_zero]
    have h0 : hcInner H lam f g = 0 := by
      by_contra hne
      have h1 := hquad (-(hcNormSq H lam f + 1) / (2 * hcInner H lam f g))
      rw [hg, mul_zero, add_zero] at h1
      have h2 : 2 * (-(hcNormSq H lam f + 1) / (2 * hcInner H lam f g)) * hcInner H lam f g =
          -(hcNormSq H lam f + 1) := by
        field_simp [hne]
      linarith
    simp [h0]
  · have hgpos : 0 < hcNormSq H lam g := lt_of_le_of_ne (hcNormSq_nonneg H hlam g) (Ne.symm hg)
    have h1 := hquad (-hcInner H lam f g / hcNormSq H lam g)
    have h2 : hcNormSq H lam f + 2 * (-hcInner H lam f g / hcNormSq H lam g) * hcInner H lam f g +
        (-hcInner H lam f g / hcNormSq H lam g) ^ 2 * hcNormSq H lam g =
        (hcNormSq H lam f * hcNormSq H lam g - (hcInner H lam f g) ^ 2) / hcNormSq H lam g := by
      field_simp [hgpos.ne']
      ring
    rw [h2] at h1
    have h3 : 0 ≤ hcNormSq H lam f * hcNormSq H lam g - (hcInner H lam f g) ^ 2 := by
      have := mul_nonneg h1 hgpos.le
      rwa [div_mul_cancel₀ _ hgpos.ne'] at this
    linarith

omit [Fintype U] [DecidableEq U] in
lemma hcBirthProb_pos {lam : U → ℝ} (hlam : ∀ v, 0 < lam v) (v : U) :
    0 < hcBirthProb lam v :=
  div_pos (hlam v) (by linarith [hlam v])

omit [Fintype U] [DecidableEq U] in
lemma hcBirthProb_lt_one {lam : U → ℝ} (hlam : ∀ v, 0 < lam v) (v : U) :
    hcBirthProb lam v < 1 := by
  unfold hcBirthProb
  rw [div_lt_one (by linarith [hlam v])]
  linarith [hlam v]

omit [Fintype U] [DecidableEq U] in
lemma hcBirthProb_le_self {lam : U → ℝ} (hlam : ∀ v, 0 < lam v) (v : U) :
    hcBirthProb lam v ≤ lam v := by
  unfold hcBirthProb
  rw [div_le_iff₀ (by linarith [hlam v])]
  nlinarith [hlam v]

lemma hcBirthProb_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma hcMarg_pos (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : U) :
    0 < hcMarg H lam v := by
  unfold hcMarg hcE
  have hmem : ({v} : Finset U) ∈ indepSets H := singleton_mem_indepSets H v
  have hsingle : hcProb H lam {v} * (if v ∈ ({v} : Finset U) then (1 : ℝ) else 0) ≤
      ∑ I ∈ indepSets H, hcProb H lam I * (if v ∈ I then (1 : ℝ) else 0) :=
    Finset.single_le_sum
      (f := fun I => hcProb H lam I * (if v ∈ I then (1 : ℝ) else 0))
      (fun I _ => mul_nonneg (hcProb_nonneg H hlam I) (by split_ifs <;> norm_num))
      hmem
  have hpos : 0 < hcProb H lam {v} := hcProb_pos H hlam {v}
  simp only [Finset.mem_singleton, ↓reduceIte, mul_one] at hsingle
  linarith

lemma hcMarg_lt_one (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : U) :
    hcMarg H lam v < 1 := by
  have hcompl : 1 - hcMarg H lam v = hcE H lam (fun I => if v ∈ I then 0 else 1) := by
    calc
      1 - hcMarg H lam v
          = hcE H lam (fun _ => 1) - hcE H lam (fun I => if v ∈ I then 1 else 0) := by
            rw [hcE_const H hlam 1]; rfl
      _ = hcE H lam (fun I => 1 - (if v ∈ I then (1 : ℝ) else 0)) := (hcE_sub H lam _ _).symm
      _ = hcE H lam (fun I => if v ∈ I then 0 else 1) :=
            hcE_congr H lam fun I _ => by split_ifs <;> ring
  have hpos : 0 < hcE H lam (fun I => if v ∈ I then 0 else 1) := by
    unfold hcE
    have hsingle : hcProb H lam (∅ : Finset U) * (if v ∈ (∅ : Finset U) then (0 : ℝ) else 1) ≤
        ∑ I ∈ indepSets H, hcProb H lam I * (if v ∈ I then (0 : ℝ) else 1) :=
      Finset.single_le_sum
        (f := fun I => hcProb H lam I * (if v ∈ I then (0 : ℝ) else 1))
        (fun I _ => mul_nonneg (hcProb_nonneg H hlam I) (by split_ifs <;> norm_num))
        (empty_mem_indepSets H)
    simp only [Finset.notMem_empty, ↓reduceIte, mul_one] at hsingle
    linarith [hcProb_pos H hlam (∅ : Finset U)]
  linarith

lemma hcSiteEnergy_nonneg (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : U) (g : Finset U → ℝ) :
    0 ≤ hcSiteEnergy H lam v g :=
  Finset.sum_nonneg fun I _ =>
    mul_nonneg (mul_nonneg (hcProb_nonneg H hlam I) (hcBirthProb_pos hlam v).le) (sq_nonneg _)

lemma hcDirichlet_nonneg (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) :
    0 ≤ hcDirichlet H lam g :=
  Finset.sum_nonneg fun v _ => hcSiteEnergy_nonneg H hlam v g

lemma hcDirichlet_sub_const (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) (c : ℝ) :
    hcDirichlet H lam (fun I => g I - c) = hcDirichlet H lam g := by
  unfold hcDirichlet hcSiteEnergy
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun I _ => ?_
  ring

/-- Bijection between independent sets containing `v` and independent sets unblocked at `v`. -/
lemma sum_indep_mem_eq_sum_indep_ubl (H : SimpleGraph U) [DecidableRel H.Adj]
    (v : U) (F : Finset U → ℝ) :
    ∑ I ∈ (indepSets H).filter (fun I => v ∈ I), F I =
      ∑ I ∈ (indepSets H).filter (fun I => v ∉ I ∧ hcUnblocked H I v), F (insert v I) := by
  symm
  refine Finset.sum_bij (fun I _ => insert v I) ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_filter] at hI ⊢
    exact ⟨indepSets_insert hI.1 hI.2.2, Finset.mem_insert_self v I⟩
  · intro I₁ hI₁ I₂ hI₂ hEq
    rw [Finset.mem_filter] at hI₁ hI₂
    have := congrArg (fun S => S.erase v) hEq
    simpa [Finset.erase_insert hI₁.2.1, Finset.erase_insert hI₂.2.1] using this
  · intro J hJ
    rw [Finset.mem_filter] at hJ
    refine ⟨J.erase v, ?_, Finset.insert_erase hJ.2⟩
    rw [Finset.mem_filter]
    exact ⟨indepSets_erase hJ.1 v, Finset.notMem_erase v J, hcUnblocked_erase hJ.1 hJ.2⟩
  · intro _ _; rfl

end HardCoreBasic

/-! ### Section 2: Step 1 — Subcritical Spectral Gap at `λ_v ≤ 1 / (4Δ)` -/

section SubcriticalGap

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Single-site heat-bath hard-core Laplacian `H_v`. -/
noncomputable def hcLapV (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (v : U) (f : Finset U → ℝ) (I : Finset U) : ℝ :=
  if v ∈ I then
    (1 - hcBirthProb lam v) * (f I - f (I.erase v))
  else if hcUnblocked H I v then
    hcBirthProb lam v * (f I - f (insert v I))
  else 0

/-- Full unit-rate heat-bath hard-core Laplacian `H = ∑_v H_v`. -/
noncomputable def hcLap (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (f : Finset U → ℝ) (I : Finset U) : ℝ :=
  ∑ v : U, hcLapV H lam v f I

lemma hcLapV_congr (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (v : U) {f g : Finset U → ℝ} (hfg : ∀ I ∈ indepSets H, f I = g I)
    {I : Finset U} (hI : I ∈ indepSets H) :
    hcLapV H lam v f I = hcLapV H lam v g I := by
  by_cases hv : v ∈ I
  · simp only [hcLapV, hv, ↓reduceIte]
    rw [hfg I hI, hfg (I.erase v) (indepSets_erase hI v)]
  · by_cases hubl : hcUnblocked H I v
    · simp only [hcLapV, hv, hubl, ↓reduceIte]
      rw [hfg I hI, hfg (insert v I) (indepSets_insert hI hubl)]
    · simp [hcLapV, hv, hubl]

lemma hcLap_congr (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    {f g : Finset U → ℝ} (hfg : ∀ I ∈ indepSets H, f I = g I)
    {I : Finset U} (hI : I ∈ indepSets H) :
    hcLap H lam f I = hcLap H lam g I :=
  Finset.sum_congr rfl fun v _ => hcLapV_congr H lam v hfg hI

lemma hcProb_insert_mul_one_sub_birth (H : SimpleGraph U) [DecidableRel H.Adj]
    {lam : U → ℝ} (hlam : ∀ v, 0 < lam v) {I : Finset U} {v : U} (hv : v ∉ I) :
    hcProb H lam (insert v I) * (1 - hcBirthProb lam v) =
      hcProb H lam I * hcBirthProb lam v := by
  rw [hcProb_insert H lam hv]
  unfold hcBirthProb
  have h1 : 1 + lam v ≠ 0 := by linarith [hlam v]
  field_simp [h1]
  ring

lemma hcInner_hcLapV (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : U) (f g : Finset U → ℝ) :
    hcInner H lam f (hcLapV H lam v g) =
      ∑ I ∈ (indepSets H).filter (fun I => v ∉ I ∧ hcUnblocked H I v),
        hcProb H lam I * hcBirthProb lam v * (f (insert v I) - f I) * (g (insert v I) - g I) := by
  unfold hcInner hcE
  have hsplit :
      ∑ I ∈ indepSets H, hcProb H lam I * (f I * hcLapV H lam v g I) =
        ∑ I ∈ (indepSets H).filter (fun I => v ∈ I),
          hcProb H lam I * (f I * ((1 - hcBirthProb lam v) * (g I - g (I.erase v)))) +
        ∑ I ∈ (indepSets H).filter (fun I => v ∉ I ∧ hcUnblocked H I v),
          hcProb H lam I * (f I * (hcBirthProb lam v * (g I - g (insert v I)))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (indepSets H) (fun I => v ∈ I)]
    congr 1
    · refine Finset.sum_congr rfl fun I hI => ?_
      have hv : v ∈ I := (Finset.mem_filter.mp hI).2
      simp [hcLapV, hv]
    · rw [← Finset.sum_filter_add_sum_filter_not ((indepSets H).filter (fun I => v ∉ I))
        (fun I => hcUnblocked H I v)]
      have hzero :
          ∑ I ∈ ((indepSets H).filter (fun I => v ∉ I)).filter (fun I => ¬ hcUnblocked H I v),
            hcProb H lam I * (f I * hcLapV H lam v g I) = 0 := by
        refine Finset.sum_eq_zero fun I hI => ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hI
        simp [hcLapV, hI.1.2, hI.2]
      rw [hzero, add_zero, Finset.filter_filter]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.mem_filter] at hI
      simp [hcLapV, hI.2.1, hI.2.2]
  rw [hsplit]
  rw [sum_indep_mem_eq_sum_indep_ubl H v
    (fun I => hcProb H lam I * (f I * ((1 - hcBirthProb lam v) * (g I - g (I.erase v)))))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.mem_filter] at hI
  rw [Finset.erase_insert hI.2.1]
  have hprob := hcProb_insert_mul_one_sub_birth H hlam hI.2.1
  calc
    hcProb H lam (insert v I) * (f (insert v I) * ((1 - hcBirthProb lam v) * (g (insert v I) - g I))) +
        hcProb H lam I * (f I * (hcBirthProb lam v * (g I - g (insert v I))))
        = (hcProb H lam (insert v I) * (1 - hcBirthProb lam v)) * f (insert v I) * (g (insert v I) - g I) +
          hcProb H lam I * hcBirthProb lam v * f I * (g I - g (insert v I)) := by ring
    _ = hcProb H lam I * hcBirthProb lam v * f (insert v I) * (g (insert v I) - g I) +
          hcProb H lam I * hcBirthProb lam v * f I * (g I - g (insert v I)) := by rw [hprob]
    _ = hcProb H lam I * hcBirthProb lam v * (f (insert v I) - f I) * (g (insert v I) - g I) := by ring

lemma hcInner_hcLapV_symm (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : U) (f g : Finset U → ℝ) :
    hcInner H lam f (hcLapV H lam v g) = hcInner H lam (hcLapV H lam v f) g := by
  rw [hcInner_comm H lam (hcLapV H lam v f) g, hcInner_hcLapV H hlam, hcInner_hcLapV H hlam]
  refine Finset.sum_congr rfl fun I _ => by ring

lemma hcInner_hcLapV_self (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : U) (f : Finset U → ℝ) :
    hcInner H lam f (hcLapV H lam v f) = hcSiteEnergy H lam v f := by
  rw [hcInner_hcLapV H hlam]
  unfold hcSiteEnergy
  refine Finset.sum_congr rfl fun I _ => by ring

lemma hcInner_hcLap_eq_sum (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (f g : Finset U → ℝ) :
    hcInner H lam f (hcLap H lam g) = ∑ v : U, hcInner H lam f (hcLapV H lam v g) := by
  unfold hcInner hcLap
  have h1 : (fun I => f I * ∑ v : U, hcLapV H lam v g I) =
      (fun I => ∑ v : U, f I * hcLapV H lam v g I) := by
    ext I; exact Finset.mul_sum _ _ _
  rw [h1, hcE_sum]

lemma hcInner_hcLap_symm (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (f g : Finset U → ℝ) :
    hcInner H lam f (hcLap H lam g) = hcInner H lam (hcLap H lam f) g := by
  rw [hcInner_comm H lam (hcLap H lam f) g, hcInner_hcLap_eq_sum, hcInner_hcLap_eq_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hcInner_hcLapV_symm H hlam, hcInner_comm]

lemma hcInner_hcLap_self (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (f : Finset U → ℝ) :
    hcInner H lam f (hcLap H lam f) = hcDirichlet H lam f := by
  rw [hcInner_hcLap_eq_sum]
  unfold hcDirichlet
  exact Finset.sum_congr rfl fun v _ => hcInner_hcLapV_self H hlam v f

lemma hcLapV_idem (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (v : U) (f : Finset U → ℝ) {I : Finset U} (hI : I ∈ indepSets H) :
    hcLapV H lam v (hcLapV H lam v f) I = hcLapV H lam v f I := by
  by_cases hv : v ∈ I
  · have hnot : v ∉ I.erase v := Finset.notMem_erase v I
    have hubl : hcUnblocked H (I.erase v) v := hcUnblocked_erase hI hv
    have hins : insert v (I.erase v) = I := Finset.insert_erase hv
    simp only [hcLapV, hv, ↓reduceIte, hnot, hubl, hins]
    ring
  · by_cases hubl : hcUnblocked H I v
    · have hins : v ∈ insert v I := Finset.mem_insert_self v I
      have her : (insert v I).erase v = I := Finset.erase_insert hv
      simp only [hcLapV, hv, ↓reduceIte, hubl, hins, her]
      ring
    · simp [hcLapV, hv, hubl]

lemma hcNormSq_hcLapV (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : U) (f : Finset U → ℝ) :
    hcNormSq H lam (hcLapV H lam v f) = hcSiteEnergy H lam v f := by
  unfold hcNormSq
  rw [← hcInner_hcLapV_symm H hlam]
  have hcongr : hcInner H lam f (hcLapV H lam v (hcLapV H lam v f)) =
      hcInner H lam f (hcLapV H lam v f) := by
    unfold hcInner
    exact hcE_congr H lam fun I hI => by rw [hcLapV_idem H lam v f hI]
  rw [hcongr, hcInner_hcLapV_self H hlam]

omit [Fintype U] in
lemma hcUnblocked_insert_of_not_adj {H : SimpleGraph U} {I : Finset U} {u v : U}
    (huv : ¬ H.Adj u v) :
    hcUnblocked H (insert v I) u ↔ hcUnblocked H I u := by
  unfold hcUnblocked
  constructor
  · intro h w hw
    exact h w (Finset.mem_insert_of_mem hw)
  · intro h w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact huv
    · exact h w hw'

omit [Fintype U] in
lemma hcUnblocked_erase_of_not_adj {H : SimpleGraph U} {I : Finset U} {u v : U}
    (huv : ¬ H.Adj u v) :
    hcUnblocked H (I.erase v) u ↔ hcUnblocked H I u := by
  unfold hcUnblocked
  constructor
  · intro h w hw
    by_cases hwv : w = v
    · subst hwv; exact huv
    · exact h w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
  · intro h w hw
    exact h w (Finset.mem_of_mem_erase hw)

lemma hcLapV_comm (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    {u v : U} (huv : ¬ H.Adj u v) (f : Finset U → ℝ) (I : Finset U) :
    hcLapV H lam u (hcLapV H lam v f) I = hcLapV H lam v (hcLapV H lam u f) I := by
  by_cases heq : u = v
  · subst heq; rfl
  have hvu : ¬ H.Adj v u := fun h => huv h.symm
  have hne : v ≠ u := Ne.symm heq
  have hu_ins : (u ∈ insert v I) ↔ u ∈ I := by simp [heq]
  have hu_er : (u ∈ I.erase v) ↔ u ∈ I := by simp [heq]
  have hv_ins : (v ∈ insert u I) ↔ v ∈ I := by simp [hne]
  have hv_er : (v ∈ I.erase u) ↔ v ∈ I := by simp [hne]
  have hubl_u_ins := hcUnblocked_insert_of_not_adj (I := I) huv
  have hubl_u_er := hcUnblocked_erase_of_not_adj (I := I) huv
  have hubl_v_ins := hcUnblocked_insert_of_not_adj (I := I) hvu
  have hubl_v_er := hcUnblocked_erase_of_not_adj (I := I) hvu
  have hins_ins : insert u (insert v I) = insert v (insert u I) := Finset.insert_comm u v I
  have her_er : (I.erase u).erase v = (I.erase v).erase u := Finset.erase_right_comm
  have hins_er1 : (insert v I).erase u = insert v (I.erase u) := by
    ext w; by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp [h1, h2, heq, hne]
  have hins_er2 : (insert u I).erase v = insert u (I.erase v) := by
    ext w; by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp [h1, h2, heq, hne]
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · simp only [hcLapV, hu, hv, hu_er, hv_er, ↓reduceIte, her_er]
    ring
  · by_cases hbv : hcUnblocked H I v
    · simp only [hcLapV, hu, hv, hbv, hu_ins, hv_er, hubl_v_er, ↓reduceIte, hins_er1]
      ring
    · simp only [hcLapV, hu, hv, hbv, hv_er, hubl_v_er, ↓reduceIte]
      ring
  · by_cases hbu : hcUnblocked H I u
    · simp only [hcLapV, hu, hv, hbu, hu_er, hv_ins, hubl_u_er, ↓reduceIte, hins_er2]
      ring
    · simp only [hcLapV, hu, hv, hbu, hu_er, hubl_u_er, ↓reduceIte]
      ring
  · by_cases hbu : hcUnblocked H I u <;> by_cases hbv : hcUnblocked H I v
    · simp only [hcLapV, hu, hv, hbu, hbv, hu_ins, hv_ins, hubl_u_ins, hubl_v_ins, ↓reduceIte,
        hins_ins]
      ring
    · simp only [hcLapV, hu, hv, hbu, hbv, hv_ins, hubl_v_ins, ↓reduceIte]
      ring
    · simp only [hcLapV, hu, hv, hbu, hbv, hu_ins, hubl_u_ins, ↓reduceIte]
      ring
    · simp only [hcLapV, hu, hv, hbu, hbv, ↓reduceIte]

lemma hcInner_hcLapV_nonadj_nonneg (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {u v : U} (huv : ¬ H.Adj u v) (f : Finset U → ℝ) :
    0 ≤ hcInner H lam (hcLapV H lam u f) (hcLapV H lam v f) := by
  have heq : hcInner H lam (hcLapV H lam u f) (hcLapV H lam v f) =
      hcNormSq H lam (hcLapV H lam u (hcLapV H lam v f)) := by
    calc
      hcInner H lam (hcLapV H lam u f) (hcLapV H lam v f)
          = hcInner H lam (hcLapV H lam u (hcLapV H lam u f)) (hcLapV H lam v f) := by
            unfold hcInner
            exact hcE_congr H lam fun I hI => by rw [hcLapV_idem H lam u f hI]
      _ = hcInner H lam (hcLapV H lam u f) (hcLapV H lam u (hcLapV H lam v f)) := by
            rw [hcInner_comm, hcInner_hcLapV_symm H hlam, hcInner_comm]
      _ = hcInner H lam (hcLapV H lam u f)
            (hcLapV H lam u (hcLapV H lam v (hcLapV H lam v f))) := by
            unfold hcInner
            refine hcE_congr H lam fun I hI => ?_
            congr 1
            exact hcLapV_congr H lam u (fun J hJ => (hcLapV_idem H lam v f hJ).symm) hI
      _ = hcInner H lam (hcLapV H lam u f)
            (hcLapV H lam v (hcLapV H lam u (hcLapV H lam v f))) := by
            unfold hcInner
            exact hcE_congr H lam fun I _ => by rw [hcLapV_comm H lam huv]
      _ = hcInner H lam (hcLapV H lam v (hcLapV H lam u f))
            (hcLapV H lam u (hcLapV H lam v f)) := by
            rw [hcInner_hcLapV_symm H hlam]
      _ = hcNormSq H lam (hcLapV H lam u (hcLapV H lam v f)) := by
            unfold hcNormSq hcInner
            exact hcE_congr H lam fun I _ => by rw [hcLapV_comm H lam huv]
  rw [heq]
  exact hcNormSq_nonneg H hlam _

/-- Birth-only part `d_v(I)` of `(H_v f)(I)`. -/
noncomputable def hcBirthDiff (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (v : U) (f : Finset U → ℝ) (I : Finset U) : ℝ :=
  if v ∉ I ∧ hcUnblocked H I v then
    hcBirthProb lam v * (f I - f (insert v I))
  else 0

lemma hcNormSq_hcBirthDiff (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (v : U) (f : Finset U → ℝ) :
    hcNormSq H lam (hcBirthDiff H lam v f) = hcBirthProb lam v * hcSiteEnergy H lam v f := by
  unfold hcNormSq hcInner hcE hcBirthDiff hcSiteEnergy
  rw [Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (indepSets H) (fun I => v ∉ I ∧ hcUnblocked H I v)]
  have hzero :
      ∑ I ∈ (indepSets H).filter (fun I => ¬ (v ∉ I ∧ hcUnblocked H I v)),
        hcProb H lam I *
          ((if v ∉ I ∧ hcUnblocked H I v then hcBirthProb lam v * (f I - f (insert v I)) else 0) *
           (if v ∉ I ∧ hcUnblocked H I v then hcBirthProb lam v * (f I - f (insert v I)) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun I hI => ?_
    have hnot := (Finset.mem_filter.mp hI).2
    simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hcond := (Finset.mem_filter.mp hI).2
  dsimp only
  rw [if_pos hcond]
  ring

lemma hcLapV_mul_of_adj (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    {u v : U} (huv : H.Adj u v) (f : Finset U → ℝ) {I : Finset U} (hI : I ∈ indepSets H) :
    hcLapV H lam u f I * hcLapV H lam v f I =
      hcBirthDiff H lam u f I * hcBirthDiff H lam v f I := by
  rw [mem_indepSets_iff] at hI
  by_cases hu : u ∈ I
  · have hv : v ∉ I := fun hv => hI u hu v hv huv
    have hbv : ¬ hcUnblocked H I v := fun h => h u hu huv.symm
    simp [hcLapV, hcBirthDiff, hu, hv, hbv]
  · by_cases hv : v ∈ I
    · have hbu : ¬ hcUnblocked H I u := fun h => h v hv huv
      simp [hcLapV, hcBirthDiff, hu, hv, hbu]
    · by_cases hbu : hcUnblocked H I u <;> by_cases hbv : hcUnblocked H I v <;>
        simp [hcLapV, hcBirthDiff, hu, hv, hbu, hbv]

lemma hcInner_hcLapV_adj_ge (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {u v : U} (huv : H.Adj u v) (f : Finset U → ℝ) :
    -(1 / 2 : ℝ) * (hcBirthProb lam u * hcSiteEnergy H lam u f +
        hcBirthProb lam v * hcSiteEnergy H lam v f) ≤
      hcInner H lam (hcLapV H lam u f) (hcLapV H lam v f) := by
  have heq : hcInner H lam (hcLapV H lam u f) (hcLapV H lam v f) =
      hcInner H lam (hcBirthDiff H lam u f) (hcBirthDiff H lam v f) := by
    unfold hcInner
    exact hcE_congr H lam fun I hI => hcLapV_mul_of_adj H lam huv f hI
  rw [heq, ← hcNormSq_hcBirthDiff H lam u f, ← hcNormSq_hcBirthDiff H lam v f]
  have hnn : 0 ≤ hcNormSq H lam (fun I => hcBirthDiff H lam u f I + hcBirthDiff H lam v f I) :=
    hcNormSq_nonneg H hlam _
  have hexp : hcNormSq H lam (fun I => hcBirthDiff H lam u f I + hcBirthDiff H lam v f I) =
      hcNormSq H lam (hcBirthDiff H lam u f) +
        2 * hcInner H lam (hcBirthDiff H lam u f) (hcBirthDiff H lam v f) +
        hcNormSq H lam (hcBirthDiff H lam v f) := by
    unfold hcNormSq hcInner
    have hfun : (fun I => (hcBirthDiff H lam u f I + hcBirthDiff H lam v f I) *
        (hcBirthDiff H lam u f I + hcBirthDiff H lam v f I)) =
        (fun I => hcBirthDiff H lam u f I * hcBirthDiff H lam u f I +
          2 * (hcBirthDiff H lam u f I * hcBirthDiff H lam v f I) +
          hcBirthDiff H lam v f I * hcBirthDiff H lam v f I) := by
      ext I; ring
    rw [hfun, hcE_add, hcE_add, hcE_smul]
  linarith

/-- Bochner inequality `‖H f‖² ≥ (3/4) ⟨f, H f⟩` in the subcritical regime `λ_v ≤ 1/(4Δ)`. -/
lemma hcNormSq_hcLap_ge (H : SimpleGraph U) [DecidableRel H.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, H.degree v ≤ Δ) {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1 / (4 * (Δ : ℝ))) (f : Finset U → ℝ) :
    (3 / 4 : ℝ) * hcDirichlet H lam f ≤ hcNormSq H lam (hcLap H lam f) := by
  have hlamPos : ∀ v, 0 < lam v := fun v => (hlam v).1
  have hexpand : hcNormSq H lam (hcLap H lam f) =
      ∑ u : U, ∑ v : U, hcInner H lam (hcLapV H lam u f) (hcLapV H lam v f) := by
    unfold hcNormSq hcInner hcLap
    have hfun : (fun I => (∑ u : U, hcLapV H lam u f I) * (∑ v : U, hcLapV H lam v f I)) =
        (fun I => ∑ u : U, ∑ v : U, hcLapV H lam u f I * hcLapV H lam v f I) := by
      ext I
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    rw [hfun, hcE_sum]
    refine Finset.sum_congr rfl fun u _ => hcE_sum H lam _ _
  rw [hexpand]
  have hpair : ∀ u v : U,
      (if u = v then hcSiteEnergy H lam u f
       else if H.Adj u v then
         -(1 / 2 : ℝ) * (hcBirthProb lam u * hcSiteEnergy H lam u f +
           hcBirthProb lam v * hcSiteEnergy H lam v f)
       else 0) ≤
      hcInner H lam (hcLapV H lam u f) (hcLapV H lam v f) := by
    intro u v
    split_ifs with huv hadj
    · subst huv
      exact (hcNormSq_hcLapV H hlamPos u f).symm.le
    · exact hcInner_hcLapV_adj_ge H hlamPos hadj f
    · exact hcInner_hcLapV_nonadj_nonneg H hlamPos hadj f
  have hsum_le :
      ∑ u : U, ∑ v : U,
        (if u = v then hcSiteEnergy H lam u f
         else if H.Adj u v then
           -(1 / 2 : ℝ) * (hcBirthProb lam u * hcSiteEnergy H lam u f +
             hcBirthProb lam v * hcSiteEnergy H lam v f)
         else 0) ≤
      ∑ u : U, ∑ v : U, hcInner H lam (hcLapV H lam u f) (hcLapV H lam v f) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair u v
  have hlhs :
      ∑ u : U, ∑ v : U,
        (if u = v then hcSiteEnergy H lam u f
         else if H.Adj u v then
           -(1 / 2 : ℝ) * (hcBirthProb lam u * hcSiteEnergy H lam u f +
             hcBirthProb lam v * hcSiteEnergy H lam v f)
         else 0) =
      ∑ u : U, (1 - (H.degree u : ℝ) * hcBirthProb lam u) * hcSiteEnergy H lam u f := by
    have hsplit : ∀ u v : U,
        (if u = v then hcSiteEnergy H lam u f
         else if H.Adj u v then
           -(1 / 2 : ℝ) * (hcBirthProb lam u * hcSiteEnergy H lam u f +
             hcBirthProb lam v * hcSiteEnergy H lam v f)
         else 0) =
        (if u = v then hcSiteEnergy H lam u f else 0) +
        (if H.Adj u v then -(1 / 2 : ℝ) * (hcBirthProb lam u * hcSiteEnergy H lam u f) else 0) +
        (if H.Adj u v then -(1 / 2 : ℝ) * (hcBirthProb lam v * hcSiteEnergy H lam v f) else 0) := by
      intro u v
      by_cases huv : u = v
      · subst huv
        simp
      · by_cases hadj : H.Adj u v
        · simp [huv, hadj]; ring
        · simp [huv, hadj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag : ∑ u : U, ∑ v : U, (if u = v then hcSiteEnergy H lam u f else 0) =
        ∑ u : U, hcSiteEnergy H lam u f := by
      refine Finset.sum_congr rfl fun u _ => by simp
    have hfirst :
        ∑ u : U, ∑ v : U,
          (if H.Adj u v then -(1 / 2 : ℝ) * (hcBirthProb lam u * hcSiteEnergy H lam u f) else 0) =
        ∑ u : U, -(1 / 2 : ℝ) * (H.degree u : ℝ) * hcBirthProb lam u * hcSiteEnergy H lam u f := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v : U => H.Adj u v) = H.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      ring
    have hsecond :
        ∑ u : U, ∑ v : U,
          (if H.Adj u v then -(1 / 2 : ℝ) * (hcBirthProb lam v * hcSiteEnergy H lam v f) else 0) =
        ∑ v : U, -(1 / 2 : ℝ) * (H.degree v : ℝ) * hcBirthProb lam v * hcSiteEnergy H lam v f := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun u : U => H.Adj u v) = H.neighborFinset v := by
        ext u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [hfilt, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      ring
    rw [hdiag, hfirst, hsecond, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hlhs] at hsum_le
  have h34 : (3 / 4 : ℝ) * hcDirichlet H lam f ≤
      ∑ u : U, (1 - (H.degree u : ℝ) * hcBirthProb lam u) * hcSiteEnergy H lam u f := by
    unfold hcDirichlet
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hcSiteEnergy_nonneg H hlamPos u f)
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
    have hdu : (H.degree u : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg u
    have hbu : hcBirthProb lam u ≤ 1 / (4 * (Δ : ℝ)) :=
      (hcBirthProb_le_self hlamPos u).trans (hlam u).2
    have hprod : (H.degree u : ℝ) * hcBirthProb lam u ≤ (Δ : ℝ) * (1 / (4 * (Δ : ℝ))) :=
      mul_le_mul hdu hbu (hcBirthProb_pos hlamPos u).le hΔpos.le
    have hsimp : (Δ : ℝ) * (1 / (4 * (Δ : ℝ))) = 1 / 4 := by
      field_simp [hΔpos.ne']
    linarith
  exact h34.trans hsum_le

/-- Irreducibility: zero Dirichlet energy implies `f` is constant on `indepSets H`. -/
lemma hcDirichlet_eq_zero_const (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {f : Finset U → ℝ} (hf : hcDirichlet H lam f = 0) :
    ∀ I ∈ indepSets H, f I = f ∅ := by
  have hstep : ∀ v : U, ∀ I ∈ (indepSets H).filter (fun I => v ∉ I ∧ hcUnblocked H I v),
      f (insert v I) = f I := by
    intro v I hI
    have hv0 : hcSiteEnergy H lam v f = 0 := by
      have hsum : ∑ u : U, hcSiteEnergy H lam u f = 0 := hf
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
        hcSiteEnergy_nonneg H hlam u f).mp hsum v (Finset.mem_univ v)
    have hterm : hcProb H lam I * hcBirthProb lam v * (f (insert v I) - f I) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg fun J _ =>
        mul_nonneg (mul_nonneg (hcProb_nonneg H hlam J) (hcBirthProb_pos hlam v).le)
          (sq_nonneg _)).mp hv0 I hI
    have hpos : 0 < hcProb H lam I * hcBirthProb lam v :=
      mul_pos (hcProb_pos H hlam I) (hcBirthProb_pos hlam v)
    have hsq : (f (insert v I) - f I) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hterm with h0 | h0
      · linarith
      · exact h0
    linarith [sq_eq_zero_iff.mp hsq]
  intro I
  induction hcard : I.card using Nat.strong_induction_on generalizing I with
  | h n ih =>
    intro hI
    by_cases hempty : I = ∅
    · subst hempty; rfl
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let I' := I.erase v
      have hI' : I' ∈ indepSets H := indepSets_erase hI v
      have hcard' : I'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hv
      have hmem : I' ∈ (indepSets H).filter (fun J => v ∉ J ∧ hcUnblocked H J v) := by
        rw [Finset.mem_filter]
        exact ⟨hI', Finset.notMem_erase v I, hcUnblocked_erase hI hv⟩
      have heq1 : f I = f I' := by
        have := hstep v I' hmem
        rwa [Finset.insert_erase hv] at this
      rw [heq1]
      exact ih I'.card hcard' I' rfl hI'

/-- Extend a function defined on the subtype `{I // I ∈ indepSets H}` by zero outside. -/
noncomputable def extIndep (H : SimpleGraph U) [DecidableRel H.Adj]
    (u : {I : Finset U // I ∈ indepSets H} → ℝ) (I : Finset U) : ℝ :=
  if h : I ∈ indepSets H then u ⟨I, h⟩ else 0

lemma hcLap_add (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (f g : Finset U → ℝ) (I : Finset U) :
    hcLap H lam (fun J => f J + g J) I = hcLap H lam f I + hcLap H lam g I := by
  unfold hcLap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold hcLapV
  split_ifs <;> ring

lemma hcLap_smul (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (c : ℝ) (f : Finset U → ℝ) (I : Finset U) :
    hcLap H lam (fun J => c * f J) I = c * hcLap H lam f I := by
  unfold hcLap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold hcLapV
  split_ifs <;> ring

lemma hcE_hcLap (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (f : Finset U → ℝ) :
    hcE H lam (hcLap H lam f) = 0 := by
  have h1 : hcE H lam (hcLap H lam f) = hcInner H lam (fun _ => 1) (hcLap H lam f) := by
    unfold hcInner
    exact hcE_congr H lam fun I _ => by ring
  rw [h1, hcInner_hcLap_symm H hlam]
  have hconst : ∀ I : Finset U, hcLap H lam (fun _ => 1) I = 0 := by
    intro I
    unfold hcLap hcLapV
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs <;> ring
  unfold hcInner
  have h2 : hcE H lam (fun I => hcLap H lam (fun _ => 1) I * f I) = hcE H lam (fun _ => 0) :=
    hcE_congr H lam fun I _ => by simp [hconst I]
  rw [h2, hcE_const H hlam]

/-- **Step 1 (Subcritical hard-core spectral gap)**: when `0 < λ_v ≤ 1 / (4Δ)` on a graph of
maximum degree at most `Δ ≥ 1`, the unit-rate heat-bath Laplacian has spectral gap at least `3/4`. -/
theorem hardCore_subcritical_gap (H : SimpleGraph U) [DecidableRel H.Adj]
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, H.degree v ≤ Δ) {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1 / (4 * (Δ : ℝ))) (g : Finset U → ℝ) :
    (3 / 4 : ℝ) * hcVar H lam g ≤ hcDirichlet H lam g := by
  have hlamPos : ∀ v, 0 < lam v := fun v => (hlam v).1
  let W : Submodule ℝ ({I : Finset U // I ∈ indepSets H} → ℝ) :=
    { carrier := {u | hcE H lam (extIndep H u) = 0}
      zero_mem' := by
        show hcE H lam (extIndep H 0) = 0
        have : hcE H lam (extIndep H 0) = hcE H lam (fun _ => 0) :=
          hcE_congr H lam fun I hI => by simp [extIndep, hI]
        rw [this, hcE_const H hlamPos]
      add_mem' := by
        intro a b ha hb
        show hcE H lam (extIndep H (a + b)) = 0
        have h1 : hcE H lam (extIndep H (a + b)) =
            hcE H lam (fun I => extIndep H a I + extIndep H b I) :=
          hcE_congr H lam fun I hI => by simp [extIndep, hI]
        rw [h1, hcE_add, ha, hb, add_zero]
      smul_mem' := by
        intro c a ha
        show hcE H lam (extIndep H (c • a)) = 0
        have h1 : hcE H lam (extIndep H (c • a)) =
            hcE H lam (fun I => c * extIndep H a I) :=
          hcE_congr H lam fun I hI => by simp [extIndep, hI]
        rw [h1, hcE_smul, ha, mul_zero] }
  let L : W →ₗ[ℝ] W :=
    { toFun := fun u =>
        ⟨fun I => hcLap H lam (extIndep H u.1) I.1, by
          show hcE H lam (extIndep H (fun I => hcLap H lam (extIndep H u.1) I.1)) = 0
          have h1 : hcE H lam (extIndep H (fun I => hcLap H lam (extIndep H u.1) I.1)) =
              hcE H lam (hcLap H lam (extIndep H u.1)) :=
            hcE_congr H lam fun I hI => by simp [extIndep, hI]
          rw [h1, hcE_hcLap H hlamPos]⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext I
        change hcLap H lam (extIndep H (a.1 + b.1)) I.1 =
          hcLap H lam (extIndep H a.1) I.1 + hcLap H lam (extIndep H b.1) I.1
        have h1 : hcLap H lam (extIndep H (a.1 + b.1)) I.1 =
            hcLap H lam (fun J => extIndep H a.1 J + extIndep H b.1 J) I.1 :=
          hcLap_congr H lam (fun J hJ => by simp [extIndep, hJ]) I.2
        rw [h1, hcLap_add]
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext I
        change hcLap H lam (extIndep H (c • a.1)) I.1 =
          c * hcLap H lam (extIndep H a.1) I.1
        have h1 : hcLap H lam (extIndep H (c • a.1)) I.1 =
            hcLap H lam (fun J => c * extIndep H a.1 J) I.1 :=
          hcLap_congr H lam (fun J hJ => by simp [extIndep, hJ]) I.2
        rw [h1, hcLap_smul] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hzero : ∀ I ∈ indepSets H, hcLap H lam (extIndep H u.1) I = 0 := by
      intro I hI
      have := congrFun (congrArg Subtype.val hu) ⟨I, hI⟩
      simpa [L] using this
    have hdir : hcDirichlet H lam (extIndep H u.1) = 0 := by
      rw [← hcInner_hcLap_self H hlamPos]
      unfold hcInner
      have h1 : hcE H lam (fun I => extIndep H u.1 I * hcLap H lam (extIndep H u.1) I) =
          hcE H lam (fun _ => 0) :=
        hcE_congr H lam fun I hI => by simp [hzero I hI]
      rw [h1, hcE_const H hlamPos]
    have hconst := hcDirichlet_eq_zero_const H hlamPos hdir
    have hu0 : hcE H lam (extIndep H u.1) = 0 := u.2
    have hmean : extIndep H u.1 ∅ = 0 := by
      have h1 : hcE H lam (extIndep H u.1) = hcE H lam (fun _ => extIndep H u.1 ∅) :=
        hcE_congr H lam hconst
      rw [hcE_const H hlamPos] at h1
      linarith
    apply Subtype.ext
    funext I
    have hval := hconst I.1 I.2
    rw [hmean] at hval
    simpa [extIndep, I.2] using hval
  have hLsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp hLinj
  let g0 : Finset U → ℝ := fun I => g I - hcE H lam g
  let y : W :=
    ⟨fun I => g0 I.1, by
      show hcE H lam (extIndep H (fun I => g0 I.1)) = 0
      have h1 : hcE H lam (extIndep H (fun I => g0 I.1)) = hcE H lam g0 :=
        hcE_congr H lam fun I hI => by simp [extIndep, hI]
      rw [h1]
      dsimp only [g0]
      rw [hcE_sub, hcE_const H hlamPos, sub_self]⟩
  obtain ⟨x, hx⟩ := hLsurj y
  let fx : Finset U → ℝ := extIndep H x.1
  let fy : Finset U → ℝ := extIndep H y.1
  have hHfx : ∀ I ∈ indepSets H, hcLap H lam fx I = fy I := by
    intro I hI
    have h1 := congrFun (congrArg Subtype.val hx) ⟨I, hI⟩
    simpa [L, fx, fy, extIndep, hI] using h1
  have hCS : (hcInner H lam fx (hcLap H lam fy)) ^ 2 ≤
      hcInner H lam fx (hcLap H lam fx) * hcInner H lam fy (hcLap H lam fy) := by
    have hquad : ∀ t : ℝ,
        0 ≤ hcInner H lam fx (hcLap H lam fx) +
          2 * t * hcInner H lam fx (hcLap H lam fy) +
          t ^ 2 * hcInner H lam fy (hcLap H lam fy) := by
      intro t
      have hnn : 0 ≤ hcInner H lam (fun I => fx I + t * fy I)
          (hcLap H lam (fun I => fx I + t * fy I)) := by
        rw [hcInner_hcLap_self H hlamPos]
        exact hcDirichlet_nonneg H hlamPos _
      have hexp :
          hcInner H lam (fun I => fx I + t * fy I) (hcLap H lam (fun I => fx I + t * fy I)) =
            hcInner H lam fx (hcLap H lam fx) +
              2 * t * hcInner H lam fx (hcLap H lam fy) +
              t ^ 2 * hcInner H lam fy (hcLap H lam fy) := by
        have h1 : hcInner H lam (fun I => fx I + t * fy I)
            (hcLap H lam (fun I => fx I + t * fy I)) =
            hcInner H lam (fun I => fx I + t * fy I)
              (fun I => hcLap H lam fx I + t * hcLap H lam fy I) := by
          unfold hcInner
          refine hcE_congr H lam fun I _ => ?_
          rw [hcLap_add, hcLap_smul]
        rw [h1]
        unfold hcInner
        have h2 : (fun I => (fx I + t * fy I) * (hcLap H lam fx I + t * hcLap H lam fy I)) =
            (fun I => fx I * hcLap H lam fx I +
              t * (fx I * hcLap H lam fy I) +
              t * (fy I * hcLap H lam fx I) +
              t ^ 2 * (fy I * hcLap H lam fy I)) := by
          ext I; ring
        rw [h2, hcE_add, hcE_add, hcE_add, hcE_smul, hcE_smul, hcE_smul]
        have hsym : hcE H lam (fun I => fy I * hcLap H lam fx I) =
            hcE H lam (fun I => fx I * hcLap H lam fy I) := by
          change hcInner H lam fy (hcLap H lam fx) = hcInner H lam fx (hcLap H lam fy)
          rw [hcInner_hcLap_symm H hlamPos, hcInner_comm]
        rw [hsym]
        ring
      linarith
    have hByy_nn : 0 ≤ hcInner H lam fy (hcLap H lam fy) := by
      rw [hcInner_hcLap_self H hlamPos]
      exact hcDirichlet_nonneg H hlamPos _
    by_cases hByy : hcInner H lam fy (hcLap H lam fy) = 0
    · rw [hByy, mul_zero]
      have h0 : hcInner H lam fx (hcLap H lam fy) = 0 := by
        by_contra hne
        have h1 := hquad (-(hcInner H lam fx (hcLap H lam fx) + 1) /
          (2 * hcInner H lam fx (hcLap H lam fy)))
        rw [hByy, mul_zero, add_zero] at h1
        have h2 : 2 * (-(hcInner H lam fx (hcLap H lam fx) + 1) /
            (2 * hcInner H lam fx (hcLap H lam fy))) *
            hcInner H lam fx (hcLap H lam fy) =
            -(hcInner H lam fx (hcLap H lam fx) + 1) := by
          field_simp [hne]
        linarith
      simp [h0]
    · have hpos : 0 < hcInner H lam fy (hcLap H lam fy) :=
        lt_of_le_of_ne hByy_nn (Ne.symm hByy)
      have h1 := hquad (-hcInner H lam fx (hcLap H lam fy) / hcInner H lam fy (hcLap H lam fy))
      have h2 :
          hcInner H lam fx (hcLap H lam fx) +
            2 * (-hcInner H lam fx (hcLap H lam fy) / hcInner H lam fy (hcLap H lam fy)) *
              hcInner H lam fx (hcLap H lam fy) +
            (-hcInner H lam fx (hcLap H lam fy) / hcInner H lam fy (hcLap H lam fy)) ^ 2 *
              hcInner H lam fy (hcLap H lam fy) =
          (hcInner H lam fx (hcLap H lam fx) * hcInner H lam fy (hcLap H lam fy) -
            (hcInner H lam fx (hcLap H lam fy)) ^ 2) / hcInner H lam fy (hcLap H lam fy) := by
        field_simp [hpos.ne']
        ring
      rw [h2] at h1
      have h3 := mul_nonneg h1 hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at h3
      linarith
  have hBxy : hcInner H lam fx (hcLap H lam fy) = hcNormSq H lam fy := by
    rw [hcInner_hcLap_symm H hlamPos]
    unfold hcNormSq hcInner
    exact hcE_congr H lam fun I hI => by rw [hHfx I hI]
  have hHfx_norm : hcNormSq H lam (hcLap H lam fx) = hcNormSq H lam fy := by
    unfold hcNormSq hcInner
    exact hcE_congr H lam fun I hI => by rw [hHfx I hI]
  have hBochner : (3 / 4 : ℝ) * hcInner H lam fx (hcLap H lam fx) ≤ hcNormSq H lam fy := by
    rw [hcInner_hcLap_self H hlamPos, ← hHfx_norm]
    exact hcNormSq_hcLap_ge H Δ hΔ hdeg hlam fx
  have hfy_gap : (3 / 4 : ℝ) * hcNormSq H lam fy ≤ hcInner H lam fy (hcLap H lam fy) := by
    rw [hBxy] at hCS
    have hByy_nn : 0 ≤ hcInner H lam fy (hcLap H lam fy) := by
      rw [hcInner_hcLap_self H hlamPos]
      exact hcDirichlet_nonneg H hlamPos _
    have hnorm_nn : 0 ≤ hcNormSq H lam fy := hcNormSq_nonneg H hlamPos fy
    by_cases hnorm0 : hcNormSq H lam fy = 0
    · rw [hnorm0, mul_zero]; exact hByy_nn
    · have hnorm_pos : 0 < hcNormSq H lam fy := lt_of_le_of_ne hnorm_nn (Ne.symm hnorm0)
      have h1 : (3 / 4 : ℝ) * (hcNormSq H lam fy) ^ 2 ≤
          hcNormSq H lam fy * hcInner H lam fy (hcLap H lam fy) := by
        calc
          (3 / 4 : ℝ) * (hcNormSq H lam fy) ^ 2
              ≤ (3 / 4 : ℝ) * (hcInner H lam fx (hcLap H lam fx) *
                  hcInner H lam fy (hcLap H lam fy)) :=
                mul_le_mul_of_nonneg_left hCS (by norm_num)
          _ = ((3 / 4 : ℝ) * hcInner H lam fx (hcLap H lam fx)) *
                hcInner H lam fy (hcLap H lam fy) := by ring
          _ ≤ hcNormSq H lam fy * hcInner H lam fy (hcLap H lam fy) :=
                mul_le_mul_of_nonneg_right hBochner hByy_nn
      nlinarith
  have hnorm_eq : hcNormSq H lam fy = hcVar H lam g := by
    unfold hcNormSq hcInner hcVar
    refine hcE_congr H lam fun I hI => ?_
    simp only [fy, extIndep, hI, ↓reduceDIte, y, g0]
    ring
  have hdir_eq : hcInner H lam fy (hcLap H lam fy) = hcDirichlet H lam g := by
    rw [hcInner_hcLap_self H hlamPos]
    have h1 : hcDirichlet H lam fy = hcDirichlet H lam g0 := by
      unfold hcDirichlet hcSiteEnergy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.mem_filter] at hI
      have hins : insert v I ∈ indepSets H := indepSets_insert hI.1 hI.2.2
      simp only [fy, extIndep, hI.1, hins, ↓reduceDIte, y]
    rw [h1]
    exact hcDirichlet_sub_const H lam g (hcE H lam g)
  rwa [hnorm_eq, hdir_eq] at hfy_gap

end SubcriticalGap

/-! ### Section 3: Spectral Independence Quadratic Covariance Bound -/

section SpectralIndependence

variable {U : Type*} [Fintype U] [DecidableEq U]

lemma hcCov_diag (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (r : U) :
    hcE H lam (fun I : Finset U => ((if r ∈ I then (1 : ℝ) else 0) - hcMarg H lam r) ^ 2) =
      hcMarg H lam r * (1 - hcMarg H lam r) := by
  have h1 : (fun I : Finset U => ((if r ∈ I then (1 : ℝ) else 0) - hcMarg H lam r) ^ 2) =
      (fun I : Finset U => (1 - 2 * hcMarg H lam r) * (if r ∈ I then (1 : ℝ) else 0) +
        (hcMarg H lam r) ^ 2) := by
    ext I
    split_ifs <;> ring
  rw [h1, hcE_add, hcE_smul, hcE_const H hlam]
  change (1 - 2 * hcMarg H lam r) * hcMarg H lam r + (hcMarg H lam r) ^ 2 = _
  ring

lemma hcCov_offdiag (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {r u : U} (hru : r ≠ u) :
    hcE H lam (fun I : Finset U => ((if r ∈ I then (1 : ℝ) else 0) - hcMarg H lam r) *
        ((if u ∈ I then (1 : ℝ) else 0) - hcMarg H lam u)) =
      hcMarg H lam r * (1 - hcMarg H lam r) * hcInf H lam r u := by
  have hqr : hcMarg H lam r ≠ 0 := (hcMarg_pos H hlam r).ne'
  have hqr1 : 1 - hcMarg H lam r ≠ 0 := by linarith [hcMarg_lt_one H hlam r]
  have hsum :
      hcE H lam (fun I : Finset U => if r ∈ I ∧ u ∈ I then (1 : ℝ) else 0) +
        hcE H lam (fun I : Finset U => if r ∉ I ∧ u ∈ I then (1 : ℝ) else 0) =
      hcMarg H lam u := by
    rw [← hcE_add]
    unfold hcMarg
    refine hcE_congr H lam fun I _ => ?_
    by_cases hr : r ∈ I <;> by_cases hu : u ∈ I <;> simp [hr, hu]
  have hlhs :
      hcE H lam (fun I : Finset U => ((if r ∈ I then (1 : ℝ) else 0) - hcMarg H lam r) *
          ((if u ∈ I then (1 : ℝ) else 0) - hcMarg H lam u)) =
      hcE H lam (fun I : Finset U => if r ∈ I ∧ u ∈ I then (1 : ℝ) else 0) -
        hcMarg H lam r * hcMarg H lam u := by
    have hfun :
        (fun I : Finset U => ((if r ∈ I then (1 : ℝ) else 0) - hcMarg H lam r) *
            ((if u ∈ I then (1 : ℝ) else 0) - hcMarg H lam u)) =
        (fun I : Finset U => (if r ∈ I ∧ u ∈ I then (1 : ℝ) else 0) -
            hcMarg H lam u * (if r ∈ I then (1 : ℝ) else 0) -
            hcMarg H lam r * (if u ∈ I then (1 : ℝ) else 0) +
            hcMarg H lam r * hcMarg H lam u) := by
      ext I
      by_cases hr : r ∈ I <;> by_cases hu : u ∈ I <;> simp [hr, hu] <;> ring
    rw [hfun, hcE_add, hcE_sub, hcE_sub, hcE_smul, hcE_smul, hcE_const H hlam]
    change hcE H lam (fun I => if r ∈ I ∧ u ∈ I then 1 else 0) -
        hcMarg H lam u * hcMarg H lam r -
        hcMarg H lam r * hcMarg H lam u +
        hcMarg H lam r * hcMarg H lam u = _
    ring
  rw [hlhs]
  unfold hcInf
  rw [if_neg hru]
  have hrhs :
      hcMarg H lam r * (1 - hcMarg H lam r) *
        (hcE H lam (fun I => if r ∈ I ∧ u ∈ I then 1 else 0) / hcMarg H lam r -
         hcE H lam (fun I => if r ∉ I ∧ u ∈ I then 1 else 0) / (1 - hcMarg H lam r)) =
      (1 - hcMarg H lam r) * hcE H lam (fun I => if r ∈ I ∧ u ∈ I then 1 else 0) -
        hcMarg H lam r * hcE H lam (fun I => if r ∉ I ∧ u ∈ I then 1 else 0) := by
    field_simp [hqr, hqr1]
  rw [hrhs, ← hsum]
  ring

/-- Row-sum spectral independence implies `wᵀ Cov(π) w ≤ (1 + C) ∑_v q_v w_v²`. -/
lemma hcCov_quad_le (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {C : ℝ} (hC : 0 ≤ C)
    (hSI : ∀ r : U, ∑ u ∈ Finset.univ.erase r, |hcInf H lam r u| ≤ C)
    (w : U → ℝ) :
    hcE H lam (fun I =>
      (∑ v : U, w v * ((if v ∈ I then (1 : ℝ) else 0) - hcMarg H lam v)) ^ 2) ≤
      (1 + C) * ∑ v : U, hcMarg H lam v * w v ^ 2 := by
  let X : U → Finset U → ℝ := fun v I => (if v ∈ I then (1 : ℝ) else 0) - hcMarg H lam v
  let M : U → U → ℝ := fun r u => hcE H lam (fun I => X r I * X u I)
  have hMsym : ∀ r u, M r u = M u r := fun r u => hcE_congr H lam fun I _ => mul_comm _ _
  have hexpand :
      hcE H lam (fun I => (∑ v : U, w v * X v I) ^ 2) =
        ∑ r : U, w r ^ 2 * M r r +
        ∑ r : U, ∑ u ∈ Finset.univ.erase r, w r * w u * M r u := by
    have hfun : (fun I => (∑ v : U, w v * X v I) ^ 2) =
        (fun I => ∑ r : U, ∑ u : U, (w r * w u) * (X r I * X u I)) := by
      ext I
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hfun, hcE_sum]
    have hinner : ∀ r : U,
        hcE H lam (fun I => ∑ u : U, (w r * w u) * (X r I * X u I)) =
          w r ^ 2 * M r r + ∑ u ∈ Finset.univ.erase r, w r * w u * M r u := by
      intro r
      rw [hcE_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      congr 1
      · rw [hcE_smul]; ring
      · refine Finset.sum_congr rfl fun u _ => hcE_smul H lam _ _
    simp_rw [hinner, Finset.sum_add_distrib]
  change hcE H lam (fun I => (∑ v : U, w v * X v I) ^ 2) ≤ _
  rw [hexpand]
  have hoff_le :
      ∑ r : U, ∑ u ∈ Finset.univ.erase r, w r * w u * M r u ≤
        ∑ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| * ((w r ^ 2 + w u ^ 2) / 2) := by
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun u _ => ?_
    calc
      w r * w u * M r u ≤ |w r * w u * M r u| := le_abs_self _
      _ = |M r u| * (|w r| * |w u|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |M r u| * ((w r ^ 2 + w u ^ 2) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hsq : 0 ≤ (|w r| - |w u|) ^ 2 := sq_nonneg _
            have h1 : |w r| ^ 2 = w r ^ 2 := sq_abs _
            have h2 : |w u| ^ 2 = w u ^ 2 := sq_abs _
            nlinarith
  have hoff_eq :
      ∑ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| * ((w r ^ 2 + w u ^ 2) / 2) =
        ∑ r : U, w r ^ 2 * ∑ u ∈ Finset.univ.erase r, |M r u| := by
    have hsplit :
        ∑ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| * ((w r ^ 2 + w u ^ 2) / 2) =
          (1 / 2 : ℝ) * ∑ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| * w r ^ 2 +
          (1 / 2 : ℝ) * ∑ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| * w u ^ 2 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit]
    have hswap :
        ∑ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| * w u ^ 2 =
          ∑ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| * w r ^ 2 := by
      have h1 : ∀ f : U → U → ℝ,
          ∑ r : U, ∑ u ∈ Finset.univ.erase r, f r u =
            ∑ r : U, ∑ u : U, if r ≠ u then f r u else 0 := by
        intro f
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp [ne_comm]
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases hru : r = u
      · subst hru; simp
      · have hur : u ≠ r := Ne.symm hru
        simp [hru, hur, hMsym u r]
    rw [hswap]
    have hfactor : ∑ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| * w r ^ 2 =
        ∑ r : U, w r ^ 2 * ∑ u ∈ Finset.univ.erase r, |M r u| := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hfactor]
    ring
  have hdiag : ∀ r : U, M r r = hcMarg H lam r * (1 - hcMarg H lam r) := fun r => by
    have := hcCov_diag H hlam r
    simpa [M, X, sq] using this
  have hrow : ∀ r : U, ∑ u ∈ Finset.univ.erase r, |M r u| ≤
      C * (hcMarg H lam r * (1 - hcMarg H lam r)) := by
    intro r
    have hq_nn : 0 ≤ hcMarg H lam r * (1 - hcMarg H lam r) :=
      mul_nonneg (hcMarg_pos H hlam r).le (by linarith [hcMarg_lt_one H hlam r])
    have heq : ∑ u ∈ Finset.univ.erase r, |M r u| =
        (hcMarg H lam r * (1 - hcMarg H lam r)) *
          ∑ u ∈ Finset.univ.erase r, |hcInf H lam r u| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hru : r ≠ u := (Finset.ne_of_mem_erase hu).symm
      have hM : M r u = hcMarg H lam r * (1 - hcMarg H lam r) * hcInf H lam r u :=
        hcCov_offdiag H hlam hru
      rw [hM, abs_mul, abs_of_nonneg hq_nn]
    rw [heq, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hSI r) hq_nn
  calc
    ∑ r : U, w r ^ 2 * M r r + ∑ r : U, ∑ u ∈ Finset.univ.erase r, w r * w u * M r u
        ≤ ∑ r : U, w r ^ 2 * M r r +
            ∑ r : U, w r ^ 2 * ∑ u ∈ Finset.univ.erase r, |M r u| := by
          linarith [hoff_le, hoff_eq]
    _ ≤ ∑ r : U, w r ^ 2 * (hcMarg H lam r * (1 - hcMarg H lam r)) +
          ∑ r : U, w r ^ 2 * (C * (hcMarg H lam r * (1 - hcMarg H lam r))) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hrow r) (sq_nonneg _))
          exact le_of_eq (Finset.sum_congr rfl fun r _ => by rw [hdiag r])
    _ = (1 + C) * ∑ r : U, hcMarg H lam r * (1 - hcMarg H lam r) * w r ^ 2 := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ (1 + C) * ∑ r : U, hcMarg H lam r * w r ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by linarith)
          have hqpos : 0 ≤ hcMarg H lam r := (hcMarg_pos H hlam r).le
          have h1q : 1 - hcMarg H lam r ≤ 1 := by linarith [hcMarg_pos H hlam r]
          have hmul : hcMarg H lam r * (1 - hcMarg H lam r) ≤ hcMarg H lam r := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)

/-- Step 3 pointwise variance bound:
`∑_v q_v (E[g | v ∈ I] - E[g])² ≤ (1 + C) Var(g)`. -/
lemma hcSI_weighted_sq_le_var (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {C : ℝ} (hC : 0 ≤ C)
    (hSI : ∀ r : U, ∑ u ∈ Finset.univ.erase r, |hcInf H lam r u| ≤ C)
    (g : Finset U → ℝ) :
    ∑ v : U, hcMarg H lam v *
      (hcE H lam (fun I => if v ∈ I then g I else 0) / hcMarg H lam v - hcE H lam g) ^ 2 ≤
      (1 + C) * hcVar H lam g := by
  let w : U → ℝ := fun v =>
    hcE H lam (fun I => if v ∈ I then g I else 0) / hcMarg H lam v - hcE H lam g
  let g0 : Finset U → ℝ := fun I => g I - hcE H lam g
  let fw : Finset U → ℝ := fun I =>
    ∑ v : U, w v * ((if v ∈ I then (1 : ℝ) else 0) - hcMarg H lam v)
  let A : ℝ := ∑ v : U, hcMarg H lam v * w v ^ 2
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun v _ =>
    mul_nonneg (hcMarg_pos H hlam v).le (sq_nonneg _)
  have hinner_v : ∀ v : U,
      hcE H lam (fun I => ((if v ∈ I then (1 : ℝ) else 0) - hcMarg H lam v) * g0 I) =
        hcMarg H lam v * w v := by
    intro v
    have hqne : hcMarg H lam v ≠ 0 := (hcMarg_pos H hlam v).ne'
    have hfun :
        (fun I => ((if v ∈ I then (1 : ℝ) else 0) - hcMarg H lam v) * g0 I) =
        (fun I => (if v ∈ I then g I else 0) -
          hcE H lam g * (if v ∈ I then (1 : ℝ) else 0) -
          hcMarg H lam v * g I +
          hcMarg H lam v * hcE H lam g) := by
      ext I
      dsimp only [g0]
      split_ifs <;> ring
    rw [hfun, hcE_add, hcE_sub, hcE_sub, hcE_smul, hcE_smul, hcE_const H hlam]
    change hcE H lam (fun I => if v ∈ I then g I else 0) -
        hcE H lam g * hcMarg H lam v -
        hcMarg H lam v * hcE H lam g +
        hcMarg H lam v * hcE H lam g = hcMarg H lam v * w v
    dsimp only [w]
    field_simp [hqne]
    ring
  have hA_eq : hcInner H lam fw g0 = A := by
    unfold hcInner
    have hfun : (fun I => fw I * g0 I) =
        (fun I => ∑ v : U, w v * (((if v ∈ I then (1 : ℝ) else 0) - hcMarg H lam v) * g0 I)) := by
      ext I
      dsimp only [fw]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfun, hcE_sum]
    dsimp only [A]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hcE_smul, hinner_v v]
    ring
  have hCS : A ^ 2 ≤ hcNormSq H lam fw * hcVar H lam g := by
    have h1 := hcInner_sq_le H hlam fw g0
    rw [hA_eq] at h1
    have h2 : hcNormSq H lam g0 = hcVar H lam g := by
      unfold hcNormSq hcInner hcVar
      exact hcE_congr H lam fun I _ => by dsimp only [g0]; ring
    rwa [h2] at h1
  have hfw : hcNormSq H lam fw ≤ (1 + C) * A := by
    have h1 := hcCov_quad_le H hlam hC hSI w
    have h2 : hcNormSq H lam fw =
        hcE H lam (fun I =>
          (∑ v : U, w v * ((if v ∈ I then (1 : ℝ) else 0) - hcMarg H lam v)) ^ 2) := by
      unfold hcNormSq hcInner
      exact hcE_congr H lam fun I _ => by dsimp only [fw]; ring
    rwa [h2]
  show A ≤ (1 + C) * hcVar H lam g
  by_cases hA0 : A = 0
  · rw [hA0]
    exact mul_nonneg (by linarith) (hcVar_nonneg H hlam g)
  · have hApos : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
    have hprod : A ^ 2 ≤ ((1 + C) * A) * hcVar H lam g :=
      hCS.trans (mul_le_mul_of_nonneg_right hfw (hcVar_nonneg H hlam g))
    nlinarith

end SpectralIndependence

/-! ### Section 4: Thinning Construction, Conditional Measure, and Derivative Identity -/

section Thinning

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [Fintype U] in
lemma sum_powerset_binomial (I : Finset U) (a b : ℝ) :
    ∑ J ∈ I.powerset, a ^ J.card * b ^ (I.card - J.card) = (a + b) ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro J hJ1 hJ2
      rw [Finset.mem_powerset] at hJ1
      rw [Finset.mem_image] at hJ2
      obtain ⟨K, _, rfl⟩ := hJ2
      exact hx (hJ1 (Finset.mem_insert_self x K))
    rw [Finset.sum_union hdisj, Finset.card_insert_of_notMem hx]
    have hleft :
        ∑ J ∈ s.powerset, a ^ J.card * b ^ (s.card + 1 - J.card) =
          b * ∑ J ∈ s.powerset, a ^ J.card * b ^ (s.card - J.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have hle : J.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hJ)
      have hsub : s.card + 1 - J.card = (s.card - J.card) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hright :
        ∑ J ∈ s.powerset.image (insert x), a ^ J.card * b ^ (s.card + 1 - J.card) =
          a * ∑ J ∈ s.powerset, a ^ J.card * b ^ (s.card - J.card) := by
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ => ?_
        have hxJ : x ∉ J := fun h => hx (Finset.mem_powerset.mp hJ h)
        rw [Finset.card_insert_of_notMem hxJ]
        have hsub : s.card + 1 - (J.card + 1) = s.card - J.card := by omega
        rw [hsub, pow_succ]
        ring
      · intro J₁ hJ₁ J₂ hJ₂ hEq
        have hx₁ : x ∉ J₁ := fun h => hx (Finset.mem_powerset.mp hJ₁ h)
        have hx₂ : x ∉ J₂ := fun h => hx (Finset.mem_powerset.mp hJ₂ h)
        have := congrArg (fun S => S.erase x) hEq
        simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
    rw [hleft, hright, ih, pow_succ]
    ring

/-- Surviving vertices `U_J = U \ N_H[J]` after pinning `J`. -/
def survVerts (H : SimpleGraph U) [DecidableRel H.Adj] (J : Finset U) : Finset U :=
  Finset.univ.filter (fun v : U => v ∉ J ∧ hcUnblocked H J v)

/-- Induced subgraph `H[U_J]`. -/
abbrev indGraph (H : SimpleGraph U) [DecidableRel H.Adj] (J : Finset U) :
    SimpleGraph {u // u ∈ survVerts H J} :=
  H.induce (survVerts H J : Set U)

/-- Attenuated activities `(1 - t) λ` on `U_J`. -/
noncomputable def attLam (H : SimpleGraph U) [DecidableRel H.Adj]
    (lam : U → ℝ) (t : ℝ) (J : Finset U) : {u // u ∈ survVerts H J} → ℝ :=
  fun v => (1 - t) * lam v.1

lemma mem_survVerts_iff (H : SimpleGraph U) [DecidableRel H.Adj] (J : Finset U) (v : U) :
    v ∈ survVerts H J ↔ v ∉ J ∧ hcUnblocked H J v := by
  simp [survVerts]

/-- Lift an independent set `K` of `H[U_J]` to `J ∪ K` in `H`. -/
def liftIndep {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    (K : Finset {u // u ∈ survVerts H J}) : Finset U :=
  J ∪ K.image Subtype.val

/-- Project an independent set `I ⊇ J` of `H` to `I \ J` inside `U_J`. -/
def projIndep (H : SimpleGraph U) [DecidableRel H.Adj] (J I : Finset U) :
    Finset {u // u ∈ survVerts H J} :=
  Finset.univ.filter (fun x : {u // u ∈ survVerts H J} => x.1 ∈ I)

lemma disjoint_liftIndep {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    (K : Finset {u // u ∈ survVerts H J}) :
    Disjoint J (K.image Subtype.val) := by
  rw [Finset.disjoint_left]
  intro v hvJ hvK
  rw [Finset.mem_image] at hvK
  obtain ⟨x, _, rfl⟩ := hvK
  exact ((mem_survVerts_iff H J x.1).mp x.2).1 hvJ

lemma subset_liftIndep {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    (K : Finset {u // u ∈ survVerts H J}) :
    J ⊆ liftIndep J K :=
  Finset.subset_union_left

lemma card_liftIndep {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    (K : Finset {u // u ∈ survVerts H J}) :
    (liftIndep J K).card = J.card + K.card := by
  unfold liftIndep
  rw [Finset.card_union_of_disjoint (disjoint_liftIndep J K),
    Finset.card_image_of_injective K Subtype.val_injective]

lemma liftIndep_mem_indepSets {H : SimpleGraph U} [DecidableRel H.Adj] {J : Finset U}
    (hJ : J ∈ indepSets H) {K : Finset {u // u ∈ survVerts H J}}
    (hK : K ∈ indepSets (indGraph H J)) :
    liftIndep J K ∈ indepSets H := by
  rw [mem_indepSets_iff] at hJ hK ⊢
  intro u hu v hv
  unfold liftIndep at hu hv
  rw [Finset.mem_union, Finset.mem_image] at hu hv
  rcases hu with huJ | ⟨xu, hxuK, rfl⟩ <;>
  rcases hv with hvJ | ⟨xv, hxvK, rfl⟩
  · exact hJ u huJ v hvJ
  · exact fun hadj => ((mem_survVerts_iff H J xv.1).mp xv.2).2 u huJ hadj.symm
  · exact ((mem_survVerts_iff H J xu.1).mp xu.2).2 v hvJ
  · exact hK xu hxuK xv hxvK

lemma projIndep_mem_indepSets {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    {I : Finset U} (hI : I ∈ indepSets H) :
    projIndep H J I ∈ indepSets (indGraph H J) := by
  rw [mem_indepSets_iff] at hI ⊢
  intro x hx y hy
  rw [projIndep, Finset.mem_filter] at hx hy
  exact hI x.1 hx.2 y.1 hy.2

lemma projIndep_liftIndep {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    (K : Finset {u // u ∈ survVerts H J}) :
    projIndep H J (liftIndep J K) = K := by
  ext x
  simp only [projIndep, liftIndep, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hxJ | ⟨y, hyK, hEq⟩)
    · exact absurd hxJ ((mem_survVerts_iff H J x.1).mp x.2).1
    · have : y = x := Subtype.ext hEq
      rwa [← this]
  · intro hxK
    exact Or.inr ⟨x, hxK, rfl⟩

lemma liftIndep_projIndep {H : SimpleGraph U} [DecidableRel H.Adj] {J I : Finset U}
    (hI : I ∈ indepSets H) (hJI : J ⊆ I) :
    liftIndep J (projIndep H J I) = I := by
  ext v
  simp only [liftIndep, projIndep, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (hvJ | ⟨x, hxI, rfl⟩)
    · exact hJI hvJ
    · exact hxI
  · intro hvI
    by_cases hvJ : v ∈ J
    · exact Or.inl hvJ
    · refine Or.inr ⟨⟨v, ?_⟩, hvI, rfl⟩
      rw [mem_survVerts_iff]
      refine ⟨hvJ, fun u huJ => ?_⟩
      exact (mem_indepSets_iff H I).mp hI v hvI u (hJI huJ)

lemma mem_liftIndep_iff {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    (K : Finset {u // u ∈ survVerts H J}) (v : {u // u ∈ survVerts H J}) :
    v.1 ∈ liftIndep J K ↔ v ∈ K := by
  simp only [liftIndep, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hvJ | ⟨x, hxK, hEq⟩)
    · exact absurd hvJ ((mem_survVerts_iff H J v.1).mp v.2).1
    · have : x = v := Subtype.ext hEq
      rwa [← this]
  · intro hvK
    exact Or.inr ⟨v, hvK, rfl⟩

lemma liftIndep_insert {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    (K : Finset {u // u ∈ survVerts H J}) (v : {u // u ∈ survVerts H J}) :
    liftIndep J (insert v K) = insert v.1 (liftIndep J K) := by
  simp [liftIndep, Finset.image_insert, Finset.union_insert]

lemma hcUnblocked_liftIndep_iff {H : SimpleGraph U} [DecidableRel H.Adj] (J : Finset U)
    (K : Finset {u // u ∈ survVerts H J}) (v : {u // u ∈ survVerts H J}) :
    hcUnblocked H (liftIndep J K) v.1 ↔ hcUnblocked (indGraph H J) K v := by
  unfold hcUnblocked
  constructor
  · intro h w hw
    exact h w.1 (by simp [liftIndep, hw])
  · intro h u hu
    simp only [liftIndep, Finset.mem_union, Finset.mem_image] at hu
    rcases hu with huJ | ⟨w, hwK, rfl⟩
    · exact ((mem_survVerts_iff H J v.1).mp v.2).2 u huJ
    · exact h w hwK

lemma hcWeight_liftIndep (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (t : ℝ) (J : Finset U) (K : Finset {u // u ∈ survVerts H J}) :
    hcWeight lam (liftIndep J K) * (1 - t) ^ K.card =
      hcWeight lam J * hcWeight (attLam H lam t J) K := by
  unfold hcWeight liftIndep attLam
  rw [Finset.prod_union (disjoint_liftIndep J K),
    Finset.prod_image (fun _ _ _ _ h => Subtype.ext h),
    Finset.prod_mul_distrib, Finset.prod_const]
  ring

lemma hcProb_liftIndep (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (t : ℝ) (J : Finset U) (K : Finset {u // u ∈ survVerts H J}) :
    hcProb H lam (liftIndep J K) * (1 - t) ^ ((liftIndep J K).card - J.card) =
      hcProb H lam J * hcWeight (attLam H lam t J) K := by
  rw [card_liftIndep, Nat.add_sub_cancel_left]
  unfold hcProb
  rw [div_mul_eq_mul_div, hcWeight_liftIndep, mul_div_assoc]
  ring

/-- Sum over independent sets containing `J` rewritten as a sum over `indepSets (indGraph H J)`. -/
lemma sum_indep_supset_eq_sum_indGraph (H : SimpleGraph U) [DecidableRel H.Adj]
    {J : Finset U} (hJ : J ∈ indepSets H) (F : Finset U → ℝ) :
    ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I), F I =
      ∑ K ∈ indepSets (indGraph H J), F (liftIndep J K) := by
  symm
  refine Finset.sum_bij (fun K _ => liftIndep J K) ?_ ?_ ?_ ?_
  · intro K hK
    rw [Finset.mem_filter]
    exact ⟨liftIndep_mem_indepSets hJ hK, subset_liftIndep J K⟩
  · intro K₁ _ K₂ _ hEq
    have := congrArg (projIndep H J) hEq
    simpa [projIndep_liftIndep] using this
  · intro I hI
    rw [Finset.mem_filter] at hI
    exact ⟨projIndep H J I, projIndep_mem_indepSets J hI.1, liftIndep_projIndep hI.1 hI.2⟩
  · intro _ _; rfl

/-- Reduced thinning polynomial `P₀(t, J) = ∑_{I ⊇ J} α(I) (1 - t)^{|I| - |J|}`. -/
noncomputable def thinPoly0 (H : SimpleGraph U) [DecidableRel H.Adj]
    (α : Finset U → ℝ) (t : ℝ) (J : Finset U) : ℝ :=
  ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I), α I * (1 - t) ^ (I.card - J.card)

/-- Full thinning polynomial `P(t, J) = t^{|J|} P₀(t, J)`. -/
noncomputable def thinPoly (H : SimpleGraph U) [DecidableRel H.Adj]
    (α : Finset U → ℝ) (t : ℝ) (J : Finset U) : ℝ :=
  t ^ J.card * thinPoly0 H α t J

lemma thinPoly_eq_sum (H : SimpleGraph U) [DecidableRel H.Adj]
    (α : Finset U → ℝ) (t : ℝ) (J : Finset U) :
    thinPoly H α t J =
      ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        α I * t ^ J.card * (1 - t) ^ (I.card - J.card) := by
  unfold thinPoly thinPoly0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => by ring

noncomputable def thinW0 (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (t : ℝ) (J : Finset U) : ℝ :=
  thinPoly0 H (hcProb H lam) t J

noncomputable def thinS0 (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) (t : ℝ) (J : Finset U) : ℝ :=
  thinPoly0 H (fun I => hcProb H lam I * g I) t J

noncomputable def thinW (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (t : ℝ) (J : Finset U) : ℝ :=
  thinPoly H (hcProb H lam) t J

noncomputable def thinS (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) (t : ℝ) (J : Finset U) : ℝ :=
  thinPoly H (fun I => hcProb H lam I * g I) t J

noncomputable def thinM (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) (t : ℝ) (J : Finset U) : ℝ :=
  thinS0 H lam g t J / thinW0 H lam t J

noncomputable def thinV (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) (t : ℝ) : ℝ :=
  hcE H lam (fun I => g I ^ 2) -
    ∑ J ∈ indepSets H, t ^ J.card * (thinS0 H lam g t J) ^ 2 / thinW0 H lam t J

lemma thinW0_pos (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {t : ℝ} (ht1 : t < 1) {J : Finset U} (hJ : J ∈ indepSets H) :
    0 < thinW0 H lam t J := by
  unfold thinW0 thinPoly0
  have hmem : J ∈ (indepSets H).filter (fun I => J ⊆ I) :=
    Finset.mem_filter.mpr ⟨hJ, Finset.Subset.refl J⟩
  have hsingle : hcProb H lam J * (1 - t) ^ (J.card - J.card) ≤
      ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        hcProb H lam I * (1 - t) ^ (I.card - J.card) :=
    Finset.single_le_sum
      (f := fun I => hcProb H lam I * (1 - t) ^ (I.card - J.card))
      (fun I _ => mul_nonneg (hcProb_nonneg H hlam I) (pow_nonneg (by linarith) _))
      hmem
  simp only [Nat.sub_self, pow_zero, mul_one] at hsingle
  linarith [hcProb_pos H hlam J]

lemma thinW_pos (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {J : Finset U} (hJ : J ∈ indepSets H) :
    0 < thinW H lam t J :=
  mul_pos (pow_pos ht0 _) (thinW0_pos H hlam ht1 hJ)

lemma thinW0_eq_hcZ (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (t : ℝ) {J : Finset U} (hJ : J ∈ indepSets H) :
    thinW0 H lam t J = hcProb H lam J * hcZ (indGraph H J) (attLam H lam t J) := by
  unfold thinW0 thinPoly0 hcZ
  rw [sum_indep_supset_eq_sum_indGraph H hJ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => hcProb_liftIndep H lam t J K

lemma thinS0_eq_sum (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) (t : ℝ) {J : Finset U} (hJ : J ∈ indepSets H) :
    thinS0 H lam g t J =
      hcProb H lam J * ∑ K ∈ indepSets (indGraph H J),
        hcWeight (attLam H lam t J) K * g (liftIndep J K) := by
  unfold thinS0 thinPoly0
  rw [sum_indep_supset_eq_sum_indGraph H hJ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  have h := hcProb_liftIndep H lam t J K
  calc
    hcProb H lam (liftIndep J K) * g (liftIndep J K) *
        (1 - t) ^ ((liftIndep J K).card - J.card)
        = (hcProb H lam (liftIndep J K) * (1 - t) ^ ((liftIndep J K).card - J.card)) *
            g (liftIndep J K) := by ring
    _ = hcProb H lam J * hcWeight (attLam H lam t J) K * g (liftIndep J K) := by rw [h]
    _ = hcProb H lam J * (hcWeight (attLam H lam t J) K * g (liftIndep J K)) := by ring

lemma thinM_eq_hcE (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) (t : ℝ)
    {J : Finset U} (hJ : J ∈ indepSets H) :
    thinM H lam g t J =
      hcE (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K)) := by
  unfold thinM hcE hcProb
  rw [thinS0_eq_sum H lam g t hJ, thinW0_eq_hcZ H lam t hJ]
  have hp : hcProb H lam J ≠ 0 := (hcProb_pos H hlam J).ne'
  rw [mul_div_mul_left _ _ hp, Finset.sum_div]
  refine Finset.sum_congr rfl fun K _ => by ring

lemma thinM_eq_div (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) {t : ℝ} (ht : t ≠ 0) (J : Finset U) :
    thinM H lam g t J = thinS H lam g t J / thinW H lam t J := by
  unfold thinM thinS thinW thinPoly thinS0 thinW0
  rw [mul_div_mul_left _ _ (pow_ne_zero J.card ht)]

lemma thinV_eq_sub_div (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) {t : ℝ} (ht : t ≠ 0) :
    thinV H lam g t =
      hcE H lam (fun I => g I ^ 2) -
        ∑ J ∈ indepSets H, (thinS H lam g t J) ^ 2 / thinW H lam t J := by
  unfold thinV thinS thinW thinPoly thinS0 thinW0
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  have hpow : t ^ J.card ≠ 0 := pow_ne_zero J.card ht
  field_simp [hpow]

lemma thinW_mul_hcProb (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {t : ℝ} (ht1 : t < 1) {J : Finset U} (hJ : J ∈ indepSets H)
    (K : Finset {u // u ∈ survVerts H J}) :
    thinW H lam t J * hcProb (indGraph H J) (attLam H lam t J) K =
      hcProb H lam (liftIndep J K) * t ^ J.card *
        (1 - t) ^ ((liftIndep J K).card - J.card) := by
  change t ^ J.card * thinW0 H lam t J * hcProb (indGraph H J) (attLam H lam t J) K = _
  rw [thinW0_eq_hcZ H lam t hJ]
  have hZ : hcZ (indGraph H J) (attLam H lam t J) ≠ 0 :=
    (hcZ_pos (indGraph H J) (fun v => mul_pos (by linarith) (hlam v.1))).ne'
  have h1 : t ^ J.card * (hcProb H lam J * hcZ (indGraph H J) (attLam H lam t J)) *
      (hcWeight (attLam H lam t J) K / hcZ (indGraph H J) (attLam H lam t J)) =
      t ^ J.card * (hcProb H lam J * hcWeight (attLam H lam t J) K) := by
    field_simp [hZ]
  change t ^ J.card * (hcProb H lam J * hcZ (indGraph H J) (attLam H lam t J)) *
      (hcWeight (attLam H lam t J) K / hcZ (indGraph H J) (attLam H lam t J)) = _
  rw [h1, ← hcProb_liftIndep H lam t J K]
  ring

lemma sum_thinW_hcE (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {t : ℝ} (ht1 : t < 1) (F : Finset U → ℝ) :
    ∑ J ∈ indepSets H, thinW H lam t J *
      hcE (indGraph H J) (attLam H lam t J) (fun K => F (liftIndep J K)) =
      hcE H lam F := by
  have hinner : ∀ J ∈ indepSets H,
      thinW H lam t J *
        hcE (indGraph H J) (attLam H lam t J) (fun K => F (liftIndep J K)) =
      ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        (t ^ J.card * (1 - t) ^ (I.card - J.card)) * (hcProb H lam I * F I) := by
    intro J hJ
    unfold hcE
    rw [Finset.mul_sum, sum_indep_supset_eq_sum_indGraph H hJ]
    refine Finset.sum_congr rfl fun K _ => ?_
    have h := thinW_mul_hcProb H hlam ht1 hJ K
    calc
      thinW H lam t J * (hcProb (indGraph H J) (attLam H lam t J) K * F (liftIndep J K))
          = (thinW H lam t J * hcProb (indGraph H J) (attLam H lam t J) K) *
              F (liftIndep J K) := by ring
      _ = (hcProb H lam (liftIndep J K) * t ^ J.card *
            (1 - t) ^ ((liftIndep J K).card - J.card)) * F (liftIndep J K) := by rw [h]
      _ = (t ^ J.card * (1 - t) ^ ((liftIndep J K).card - J.card)) *
            (hcProb H lam (liftIndep J K) * F (liftIndep J K)) := by ring
  rw [Finset.sum_congr rfl hinner]
  have hrewrite :
      ∑ J ∈ indepSets H, ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        (t ^ J.card * (1 - t) ^ (I.card - J.card)) * (hcProb H lam I * F I) =
      ∑ J ∈ indepSets H, ∑ I ∈ indepSets H,
        if J ⊆ I then (t ^ J.card * (1 - t) ^ (I.card - J.card)) * (hcProb H lam I * F I)
        else 0 :=
    Finset.sum_congr rfl fun J _ => Finset.sum_filter _ _
  rw [hrewrite, Finset.sum_comm]
  unfold hcE
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← Finset.sum_filter]
  have hfilt : (indepSets H).filter (fun J => J ⊆ I) = I.powerset := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun hJI => ⟨indepSets_subset hI hJI, hJI⟩⟩
  rw [hfilt, ← Finset.sum_mul, sum_powerset_binomial]
  have h1 : t + (1 - t) = 1 := by ring
  rw [h1, one_pow, one_mul]

/-- Tower variance identity: `V(t) = ∑_J W(t, J) Var_{μ_{t, J}}(g(J ∪ ·))`. -/
lemma thinV_eq_sum_hcVar (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) {t : ℝ} (ht1 : t < 1) :
    thinV H lam g t =
      ∑ J ∈ indepSets H, thinW H lam t J *
        hcVar (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K)) := by
  have hvar : ∀ J ∈ indepSets H,
      thinW H lam t J *
        hcVar (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K)) =
      thinW H lam t J *
        hcE (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K) ^ 2) -
        t ^ J.card * (thinS0 H lam g t J) ^ 2 / thinW0 H lam t J := by
    intro J hJ
    have hlamJ : ∀ v : {u // u ∈ survVerts H J}, 0 < attLam H lam t J v :=
      fun v => mul_pos (by linarith) (hlam v.1)
    rw [hcVar_eq_sub_sq _ hlamJ, mul_sub]
    congr 1
    rw [← thinM_eq_hcE H hlam g t hJ]
    unfold thinW thinPoly thinM thinW0 thinS0
    have hW0 : thinPoly0 H (hcProb H lam) t J ≠ 0 := (thinW0_pos H hlam ht1 hJ).ne'
    field_simp [hW0]
  rw [Finset.sum_congr rfl hvar, Finset.sum_sub_distrib,
    sum_thinW_hcE H hlam ht1 (fun I => g I ^ 2)]
  rfl

lemma thinV_zero (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) :
    thinV H lam g 0 = hcVar H lam g := by
  rw [hcVar_eq_sub_sq H hlam g]
  unfold thinV
  congr 1
  rw [← Finset.add_sum_erase _ _ (empty_mem_indepSets H)]
  have hrest :
      ∑ J ∈ (indepSets H).erase ∅,
        (0 : ℝ) ^ J.card * (thinS0 H lam g 0 J) ^ 2 / thinW0 H lam 0 J = 0 := by
    refine Finset.sum_eq_zero fun J hJ => ?_
    have hne : J ≠ ∅ := Finset.ne_of_mem_erase hJ
    have hcard : J.card ≠ 0 := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)).ne'
    rw [zero_pow hcard]
    ring
  rw [hrest, add_zero]
  have hW0 : thinW0 H lam 0 (∅ : Finset U) = 1 := by
    unfold thinW0 thinPoly0
    have hfilt : (indepSets H).filter (fun I => (∅ : Finset U) ⊆ I) = indepSets H := by
      ext I; simp
    rw [hfilt]
    simpa using sum_hcProb H hlam
  have hS0 : thinS0 H lam g 0 (∅ : Finset U) = hcE H lam g := by
    unfold thinS0 thinPoly0 hcE
    have hfilt : (indepSets H).filter (fun I => (∅ : Finset U) ⊆ I) = indepSets H := by
      ext I; simp
    rw [hfilt]
    simp
  simp [hW0, hS0]

lemma continuousOn_thinPoly0 (H : SimpleGraph U) [DecidableRel H.Adj]
    (α : Finset U → ℝ) (J : Finset U) (s : Set ℝ) :
    ContinuousOn (fun t => thinPoly0 H α t J) s := by
  unfold thinPoly0
  refine continuousOn_finsetSum _ fun I _ => ?_
  exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow _)

lemma continuousOn_thinV (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) :
    ContinuousOn (thinV H lam g) (Set.Icc 0 (19 / 20)) := by
  unfold thinV
  refine continuousOn_const.sub (continuousOn_finsetSum _ fun J hJ => ?_)
  refine ContinuousOn.div ?_ (continuousOn_thinPoly0 H (hcProb H lam) J _) ?_
  · exact (continuousOn_id.pow _).mul
      ((continuousOn_thinPoly0 H (fun I => hcProb H lam I * g I) J _).pow 2)
  · intro t ht
    exact (thinW0_pos H hlam (by linarith [ht.2]) hJ).ne'

lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
  have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  simpa using h

/-- Derivative of any thinning polynomial `P(t, J)` for `t ≠ 0`. -/
lemma hasDerivAt_thinPoly (H : SimpleGraph U) [DecidableRel H.Adj]
    (α : Finset U → ℝ) (J : Finset U) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => thinPoly H α s J)
      ((J.card : ℝ) / t * thinPoly H α t J -
        (1 / t) * ∑ v ∈ survVerts H J, thinPoly H α t (insert v J)) t := by
  have hfun : (fun s => thinPoly H α s J) =
      (fun s => ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        α I * (s ^ J.card * (1 - s) ^ (I.card - J.card))) := by
    ext s
    rw [thinPoly_eq_sum]
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [hfun]
  have hterm : ∀ I ∈ (indepSets H).filter (fun I => J ⊆ I),
      HasDerivAt (fun s => α I * (s ^ J.card * (1 - s) ^ (I.card - J.card)))
        ((J.card : ℝ) / t * (α I * t ^ J.card * (1 - t) ^ (I.card - J.card)) -
          (1 / t) * ∑ v ∈ I \ J,
            α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card)) t := by
    intro I hI
    rw [Finset.mem_filter] at hI
    have hd1 : HasDerivAt (fun s : ℝ => s ^ J.card) ((J.card : ℝ) * t ^ (J.card - 1)) t := by
      simpa using hasDerivAt_pow J.card t
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (I.card - J.card))
        (((I.card - J.card : ℕ) : ℝ) * (1 - t) ^ (I.card - J.card - 1) * (-1)) t :=
      (hasDerivAt_one_sub t).fun_pow (I.card - J.card)
    have hprod :
        HasDerivAt (fun s => α I * (s ^ J.card * (1 - s) ^ (I.card - J.card)))
          (α I * (((J.card : ℝ) * t ^ (J.card - 1)) * (1 - t) ^ (I.card - J.card) +
            t ^ J.card * (((I.card - J.card : ℕ) : ℝ) * (1 - t) ^ (I.card - J.card - 1) * (-1)))) t :=
      (hd1.fun_mul hd2).const_mul (α I)
    have hpart1 : (J.card : ℝ) * t ^ (J.card - 1) = (J.card : ℝ) / t * t ^ J.card := by
      cases hk : J.card with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp [ht]
    have hpart2 :
        α I * (t ^ J.card * (((I.card - J.card : ℕ) : ℝ) * (1 - t) ^ (I.card - J.card - 1) * (-1))) =
        -((1 / t) * ∑ v ∈ I \ J,
          α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card)) := by
      have hconst :
          ∑ v ∈ I \ J, α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card) =
          ((I \ J).card : ℝ) *
            (α I * (t ^ J.card * t) * (1 - t) ^ (I.card - J.card - 1)) := by
        have hcongr :
            ∑ v ∈ I \ J, α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card) =
            ∑ _v ∈ I \ J, α I * (t ^ J.card * t) * (1 - t) ^ (I.card - J.card - 1) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvJ : v ∉ J := (Finset.mem_sdiff.mp hv).2
          rw [Finset.card_insert_of_notMem hvJ, pow_succ]
          have hsub : I.card - (J.card + 1) = I.card - J.card - 1 := by omega
          rw [hsub]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hconst, Finset.card_sdiff_of_subset hI.2]
      field_simp [ht]
    have hderiv_eq :
        α I * (((J.card : ℝ) * t ^ (J.card - 1)) * (1 - t) ^ (I.card - J.card) +
          t ^ J.card * (((I.card - J.card : ℕ) : ℝ) * (1 - t) ^ (I.card - J.card - 1) * (-1))) =
        (J.card : ℝ) / t * (α I * t ^ J.card * (1 - t) ^ (I.card - J.card)) -
          (1 / t) * ∑ v ∈ I \ J,
            α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card) := by
      rw [mul_add, hpart2, hpart1]
      ring
    rwa [hderiv_eq] at hprod
  have hsum : HasDerivAt
      (fun s => ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        α I * (s ^ J.card * (1 - s) ^ (I.card - J.card)))
      (∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        ((J.card : ℝ) / t * (α I * t ^ J.card * (1 - t) ^ (I.card - J.card)) -
          (1 / t) * ∑ v ∈ I \ J,
            α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card))) t :=
    HasDerivAt.fun_sum hterm
  have hsum_eq :
      ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        ((J.card : ℝ) / t * (α I * t ^ J.card * (1 - t) ^ (I.card - J.card)) -
          (1 / t) * ∑ v ∈ I \ J,
            α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card)) =
      (J.card : ℝ) / t * thinPoly H α t J -
        (1 / t) * ∑ v ∈ survVerts H J, thinPoly H α t (insert v J) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    · rw [thinPoly_eq_sum]
    · congr 1
      have hlhs :
          ∑ v ∈ survVerts H J, thinPoly H α t (insert v J) =
            ∑ v ∈ survVerts H J, ∑ I ∈ (indepSets H).filter (fun I => insert v J ⊆ I),
              α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card) :=
        Finset.sum_congr rfl fun v _ => thinPoly_eq_sum H α t (insert v J)
      rw [hlhs]
      have h1 :
          ∑ v ∈ survVerts H J, ∑ I ∈ (indepSets H).filter (fun I => insert v J ⊆ I),
            α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card) =
          ∑ v : U, ∑ I ∈ indepSets H,
            if v ∈ survVerts H J ∧ insert v J ⊆ I then
              α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card)
            else 0 := by
        simp_rw [Finset.sum_filter]
        rw [show survVerts H J = Finset.univ.filter (· ∈ survVerts H J) by ext; simp,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ survVerts H J <;> simp [hv]
      have h2 :
          ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I), ∑ v ∈ I \ J,
            α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card) =
          ∑ I ∈ indepSets H, ∑ v : U,
            if J ⊆ I ∧ v ∈ I \ J then
              α I * t ^ (insert v J).card * (1 - t) ^ (I.card - (insert v J).card)
            else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hJI : J ⊆ I
        · simp only [hJI, true_and, ↓reduceIte]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v; simp
        · simp [hJI]
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun I hI => ?_
      have hiff : (J ⊆ I ∧ v ∈ I \ J) ↔ (v ∈ survVerts H J ∧ insert v J ⊆ I) := by
        rw [mem_survVerts_iff, Finset.insert_subset_iff, Finset.mem_sdiff]
        constructor
        · rintro ⟨hJI, hvI, hvJ⟩
          refine ⟨⟨hvJ, fun u huJ => (mem_indepSets_iff H I).mp hI v hvI u (hJI huJ)⟩, hvI, hJI⟩
        · rintro ⟨⟨hvJ, _⟩, hvI, hJI⟩
          exact ⟨hJI, hvI, hvJ⟩
      simp only [hiff]
  rwa [hsum_eq] at hsum

/-- Conditional marginal relation `(1 - t) W(t, J ∪ {v}) = t W(t, J) μ_{t, J}(v ∈ K)`. -/
lemma thinW_insert_eq (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {t : ℝ} (ht1 : t < 1) {J : Finset U} (hJ : J ∈ indepSets H)
    (v : {u // u ∈ survVerts H J}) :
    (1 - t) * thinW H lam t (insert v.1 J) =
      t * thinW H lam t J * hcMarg (indGraph H J) (attLam H lam t J) v := by
  have hvJ : v.1 ∉ J := ((mem_survVerts_iff H J v.1).mp v.2).1
  unfold thinW
  rw [thinPoly_eq_sum]
  have h1 :
      (1 - t) * ∑ I ∈ (indepSets H).filter (fun I => insert v.1 J ⊆ I),
        hcProb H lam I * t ^ (insert v.1 J).card * (1 - t) ^ (I.card - (insert v.1 J).card) =
      t * ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        (if v.1 ∈ I then hcProb H lam I * t ^ J.card * (1 - t) ^ (I.card - J.card) else 0) := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.mul_sum, Finset.mul_sum]
    have hfilt : (indepSets H).filter (fun I => insert v.1 J ⊆ I) =
        (indepSets H).filter (fun I => J ⊆ I ∧ v.1 ∈ I) := by
      ext I
      simp only [Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [Finset.mem_filter] at hI
    have hcard : (insert v.1 J).card = J.card + 1 := Finset.card_insert_of_notMem hvJ
    have hle : J.card + 1 ≤ I.card := by
      rw [← hcard]
      exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hI.2.2, hI.2.1⟩)
    have hsub : I.card - J.card = (I.card - (J.card + 1)) + 1 := by omega
    rw [hcard, hsub, pow_succ, pow_succ]
    ring
  rw [h1, sum_indep_supset_eq_sum_indGraph H hJ, mul_assoc]
  congr 1
  unfold hcMarg hcE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [mem_liftIndep_iff]
  by_cases hvK : v ∈ K
  · simp only [hvK, ↓reduceIte, mul_one]
    exact (thinW_mul_hcProb H hlam ht1 hJ K).symm
  · simp [hvK]

/-- Conditional expectation relation for `S(t, J ∪ {v})`. -/
lemma thinS_insert_eq (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) {t : ℝ} (ht1 : t < 1)
    {J : Finset U} (hJ : J ∈ indepSets H) (v : {u // u ∈ survVerts H J}) :
    (1 - t) * thinS H lam g t (insert v.1 J) =
      t * thinW H lam t J *
        hcE (indGraph H J) (attLam H lam t J) (fun K => if v ∈ K then g (liftIndep J K) else 0) := by
  have hvJ : v.1 ∉ J := ((mem_survVerts_iff H J v.1).mp v.2).1
  unfold thinS
  rw [thinPoly_eq_sum]
  have h1 :
      (1 - t) * ∑ I ∈ (indepSets H).filter (fun I => insert v.1 J ⊆ I),
        (hcProb H lam I * g I) * t ^ (insert v.1 J).card *
          (1 - t) ^ (I.card - (insert v.1 J).card) =
      t * ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I),
        (if v.1 ∈ I then (hcProb H lam I * g I) * t ^ J.card * (1 - t) ^ (I.card - J.card)
         else 0) := by
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.mul_sum, Finset.mul_sum]
    have hfilt : (indepSets H).filter (fun I => insert v.1 J ⊆ I) =
        (indepSets H).filter (fun I => J ⊆ I ∧ v.1 ∈ I) := by
      ext I
      simp only [Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [Finset.mem_filter] at hI
    have hcard : (insert v.1 J).card = J.card + 1 := Finset.card_insert_of_notMem hvJ
    have hle : J.card + 1 ≤ I.card := by
      rw [← hcard]
      exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hI.2.2, hI.2.1⟩)
    have hsub : I.card - J.card = (I.card - (J.card + 1)) + 1 := by omega
    rw [hcard, hsub, pow_succ, pow_succ]
    ring
  rw [h1, sum_indep_supset_eq_sum_indGraph H hJ, mul_assoc]
  congr 1
  unfold hcE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [mem_liftIndep_iff]
  by_cases hvK : v ∈ K
  · simp only [hvK, ↓reduceIte]
    have h := thinW_mul_hcProb H hlam ht1 hJ K
    calc
      hcProb H lam (liftIndep J K) * g (liftIndep J K) * t ^ J.card *
          (1 - t) ^ ((liftIndep J K).card - J.card)
          = (hcProb H lam (liftIndep J K) * t ^ J.card *
              (1 - t) ^ ((liftIndep J K).card - J.card)) * g (liftIndep J K) := by ring
      _ = thinW H lam t J * hcProb (indGraph H J) (attLam H lam t J) K *
            g (liftIndep J K) := by rw [← h]
      _ = thinW H lam t J *
            (hcProb (indGraph H J) (attLam H lam t J) K * g (liftIndep J K)) := by ring
  · simp [hvK]

lemma thinM_insert_eq (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {J : Finset U} (hJ : J ∈ indepSets H) (v : {u // u ∈ survVerts H J}) :
    thinM H lam g t (insert v.1 J) =
      hcE (indGraph H J) (attLam H lam t J) (fun K => if v ∈ K then g (liftIndep J K) else 0) /
        hcMarg (indGraph H J) (attLam H lam t J) v := by
  rw [thinM_eq_div H lam g ht0.ne']
  have h1t : 1 - t ≠ 0 := by linarith
  have hW : thinW H lam t J ≠ 0 := (thinW_pos H hlam ht0 ht1 hJ).ne'
  have hlamJ : ∀ w : {u // u ∈ survVerts H J}, 0 < attLam H lam t J w :=
    fun w => mul_pos (by linarith) (hlam w.1)
  have hq : hcMarg (indGraph H J) (attLam H lam t J) v ≠ 0 := (hcMarg_pos _ hlamJ v).ne'
  have hW_ins := thinW_insert_eq H hlam ht1 hJ v
  have hS_ins := thinS_insert_eq H hlam g ht1 hJ v
  have hW_ins_ne : thinW H lam t (insert v.1 J) ≠ 0 :=
    (thinW_pos H hlam ht0 ht1 (indepSets_insert hJ ((mem_survVerts_iff H J v.1).mp v.2).2)).ne'
  rw [div_eq_div_iff hW_ins_ne hq]
  have hmul : (1 - t) * (thinS H lam g t (insert v.1 J) *
      hcMarg (indGraph H J) (attLam H lam t J) v) =
      (1 - t) * (hcE (indGraph H J) (attLam H lam t J)
          (fun K => if v ∈ K then g (liftIndep J K) else 0) *
        thinW H lam t (insert v.1 J)) := by
    calc
      (1 - t) * (thinS H lam g t (insert v.1 J) * hcMarg (indGraph H J) (attLam H lam t J) v)
          = ((1 - t) * thinS H lam g t (insert v.1 J)) *
              hcMarg (indGraph H J) (attLam H lam t J) v := by ring
      _ = (t * thinW H lam t J * hcE (indGraph H J) (attLam H lam t J)
              (fun K => if v ∈ K then g (liftIndep J K) else 0)) *
            hcMarg (indGraph H J) (attLam H lam t J) v := by rw [hS_ins]
      _ = hcE (indGraph H J) (attLam H lam t J)
              (fun K => if v ∈ K then g (liftIndep J K) else 0) *
            (t * thinW H lam t J * hcMarg (indGraph H J) (attLam H lam t J) v) := by ring
      _ = hcE (indGraph H J) (attLam H lam t J)
              (fun K => if v ∈ K then g (liftIndep J K) else 0) *
            ((1 - t) * thinW H lam t (insert v.1 J)) := by rw [← hW_ins]
      _ = (1 - t) * (hcE (indGraph H J) (attLam H lam t J)
              (fun K => if v ∈ K then g (liftIndep J K) else 0) *
            thinW H lam t (insert v.1 J)) := by ring
  exact mul_left_cancel₀ h1t hmul

/-- **Step 2 (Thinning variance derivative identity)** on `(0, 1)`. -/
lemma hasDerivAt_thinV (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (thinV H lam g)
      (-(1 / (1 - t)) * ∑ J ∈ indepSets H, thinW H lam t J *
        ∑ v : {u // u ∈ survVerts H J},
          hcMarg (indGraph H J) (attLam H lam t J) v *
            (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2) t := by
  have hev : (fun s => thinV H lam g s) =ᶠ[nhds t]
      (fun s => hcE H lam (fun I => g I ^ 2) -
        ∑ J ∈ indepSets H, (thinS H lam g s J) ^ 2 / thinW H lam s J) := by
    filter_upwards [Ioi_mem_nhds ht0] with s hs
    exact thinV_eq_sub_div H lam g (ne_of_gt hs)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  let S' : Finset U → ℝ := fun J =>
    (J.card : ℝ) / t * thinS H lam g t J -
      (1 / t) * ∑ v ∈ survVerts H J, thinS H lam g t (insert v J)
  let W' : Finset U → ℝ := fun J =>
    (J.card : ℝ) / t * thinW H lam t J -
      (1 / t) * ∑ v ∈ survVerts H J, thinW H lam t (insert v J)
  have hterm : ∀ J ∈ indepSets H,
      HasDerivAt (fun s => (thinS H lam g s J) ^ 2 / thinW H lam s J)
        (2 * thinM H lam g t J * S' J - (thinM H lam g t J) ^ 2 * W' J) t := by
    intro J hJ
    have hdS : HasDerivAt (fun s => thinS H lam g s J) (S' J) t :=
      hasDerivAt_thinPoly H (fun I => hcProb H lam I * g I) J ht0.ne'
    have hdW : HasDerivAt (fun s => thinW H lam s J) (W' J) t :=
      hasDerivAt_thinPoly H (hcProb H lam) J ht0.ne'
    have hWne : thinW H lam t J ≠ 0 := (thinW_pos H hlam ht0 ht1 hJ).ne'
    have hq := (hdS.fun_pow 2).fun_div hdW hWne
    have hq_eq :
        (((2 : ℕ) : ℝ) * thinS H lam g t J ^ (2 - 1) * S' J * thinW H lam t J -
          thinS H lam g t J ^ 2 * W' J) / thinW H lam t J ^ 2 =
        2 * thinM H lam g t J * S' J - (thinM H lam g t J) ^ 2 * W' J := by
      rw [thinM_eq_div H lam g ht0.ne' J]
      field_simp [hWne]
      ring
    rwa [hq_eq] at hq
  have hsub := (hasDerivAt_const t (hcE H lam (fun I => g I ^ 2))).fun_sub (HasDerivAt.fun_sum hterm)
  -- Simplify `∑_J (2 m S' - m² W')`
  have hmain :
      ∑ J ∈ indepSets H, (2 * thinM H lam g t J * S' J - (thinM H lam g t J) ^ 2 * W' J) =
      (1 / (1 - t)) * ∑ J ∈ indepSets H, thinW H lam t J *
        ∑ v : {u // u ∈ survVerts H J},
          hcMarg (indGraph H J) (attLam H lam t J) v *
            (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2 := by
    have hS_eq : ∀ J ∈ indepSets H, thinS H lam g t J = thinM H lam g t J * thinW H lam t J := by
      intro J hJ
      rw [thinM_eq_div H lam g ht0.ne' J]
      exact (div_mul_cancel₀ _ (thinW_pos H hlam ht0 ht1 hJ).ne').symm
    have hexpand :
        ∑ J ∈ indepSets H, (2 * thinM H lam g t J * S' J - (thinM H lam g t J) ^ 2 * W' J) =
        (1 / t) * ∑ J ∈ indepSets H, (J.card : ℝ) * (thinM H lam g t J) ^ 2 * thinW H lam t J -
        (1 / t) * ∑ J ∈ indepSets H, ∑ v ∈ survVerts H J,
          (2 * thinM H lam g t J * thinM H lam g t (insert v J) - (thinM H lam g t J) ^ 2) *
            thinW H lam t (insert v J) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun J hJ => ?_
      dsimp only [S', W']
      rw [hS_eq J hJ]
      have hsum_ins :
          ∑ v ∈ survVerts H J,
            (2 * thinM H lam g t J * thinM H lam g t (insert v J) - (thinM H lam g t J) ^ 2) *
              thinW H lam t (insert v J) =
          2 * thinM H lam g t J * ∑ v ∈ survVerts H J, thinS H lam g t (insert v J) -
            (thinM H lam g t J) ^ 2 * ∑ v ∈ survVerts H J, thinW H lam t (insert v J) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hins : insert v J ∈ indepSets H :=
          indepSets_insert hJ ((mem_survVerts_iff H J v).mp hv).2
        rw [hS_eq (insert v J) hins]
        ring
      rw [hsum_ins]
      ring
    rw [hexpand]
    -- Reindex `∑_J |J| m(J)² W(J) = ∑_J ∑_{v ∈ U_J} m(J ∪ {v})² W(J ∪ {v})`
    have hreindex :
        ∑ J ∈ indepSets H, (J.card : ℝ) * (thinM H lam g t J) ^ 2 * thinW H lam t J =
        ∑ J ∈ indepSets H, ∑ v ∈ survVerts H J,
          (thinM H lam g t (insert v J)) ^ 2 * thinW H lam t (insert v J) := by
      have h1 :
          ∑ J ∈ indepSets H, (J.card : ℝ) * (thinM H lam g t J) ^ 2 * thinW H lam t J =
          ∑ J ∈ indepSets H, ∑ _v ∈ J, (thinM H lam g t J) ^ 2 * thinW H lam t J := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [h1]
      have h2 :
          ∑ J ∈ indepSets H, ∑ _v ∈ J, (thinM H lam g t J) ^ 2 * thinW H lam t J =
          ∑ v : U, ∑ J ∈ (indepSets H).filter (fun J => v ∈ J),
            (thinM H lam g t J) ^ 2 * thinW H lam t J := by
        have hstep : ∀ J : Finset U,
            ∑ _v ∈ J, (thinM H lam g t J) ^ 2 * thinW H lam t J =
            ∑ v : U, if v ∈ J then (thinM H lam g t J) ^ 2 * thinW H lam t J else 0 := by
          intro J
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v; simp
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
      rw [h2]
      have h3 :
          ∑ v : U, ∑ J ∈ (indepSets H).filter (fun J => v ∈ J),
            (thinM H lam g t J) ^ 2 * thinW H lam t J =
          ∑ v : U, ∑ J ∈ (indepSets H).filter (fun J => v ∉ J ∧ hcUnblocked H J v),
            (thinM H lam g t (insert v J)) ^ 2 * thinW H lam t (insert v J) :=
        Finset.sum_congr rfl fun v _ =>
          sum_indep_mem_eq_sum_indep_ubl H v (fun J => (thinM H lam g t J) ^ 2 * thinW H lam t J)
      rw [h3]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_filter]
      rfl
    rw [hreindex, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_attach (survVerts H J)]
    rw [show (Finset.univ : Finset {u // u ∈ survVerts H J}) = (survVerts H J).attach from rfl]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hWins := thinW_insert_eq H hlam ht1 hJ v
    have h1t : 1 - t ≠ 0 := by linarith
    have hWins' : (1 / t) * thinW H lam t (insert v.1 J) =
        (1 / (1 - t)) * (thinW H lam t J * hcMarg (indGraph H J) (attLam H lam t J) v) := by
      have htne : t ≠ 0 := ht0.ne'
      field_simp [htne, h1t]
      linarith [hWins]
    calc
      1 / t *
          ((thinM H lam g t (insert v.1 J)) ^ 2 * thinW H lam t (insert v.1 J) -
            (2 * thinM H lam g t J * thinM H lam g t (insert v.1 J) - (thinM H lam g t J) ^ 2) *
              thinW H lam t (insert v.1 J))
          = (1 / t * thinW H lam t (insert v.1 J)) *
              (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2 := by ring
      _ = (1 / (1 - t) * (thinW H lam t J * hcMarg (indGraph H J) (attLam H lam t J) v)) *
            (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2 := by rw [hWins']
      _ = 1 / (1 - t) * (thinW H lam t J *
            (hcMarg (indGraph H J) (attLam H lam t J) v *
              (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2)) := by ring
  have hderiv_eq :
      0 - ∑ J ∈ indepSets H, (2 * thinM H lam g t J * S' J - (thinM H lam g t J) ^ 2 * W' J) =
      -(1 / (1 - t)) * ∑ J ∈ indepSets H, thinW H lam t J *
        ∑ v : {u // u ∈ survVerts H J},
          hcMarg (indGraph H J) (attLam H lam t J) v *
            (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2 := by
    rw [hmain]; ring
  rwa [hderiv_eq] at hsub

end Thinning

/-! ### Section 5: Differential Inequality, Comparison at `t = 19/20`, and Lemma 2.3 -/

section FieldDynamics

variable {U : Type*} [Fintype U] [DecidableEq U]

lemma indGraph_degree_le (H : SimpleGraph U) [DecidableRel H.Adj]
    (U' : Finset U) (v : {u // u ∈ U'}) :
    (H.induce (U' : Set U)).degree v ≤ H.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ((H.induce (U' : Set U)).neighborFinset v).image Subtype.val ⊆
      H.neighborFinset v.1 := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  calc
    ((H.induce (U' : Set U)).neighborFinset v).card
        = (((H.induce (U' : Set U)).neighborFinset v).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (H.neighborFinset v.1).card := Finset.card_le_card hsub

/-- Dirichlet form comparison between thinned conditional measures and the original measure. -/
lemma sum_thinW_hcDirichlet_le (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ J ∈ indepSets H, thinW H lam t J *
      hcDirichlet (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K)) ≤
      hcDirichlet H lam g := by
  have hstep1 :
      ∑ J ∈ indepSets H, thinW H lam t J *
        hcDirichlet (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K)) ≤
      ∑ J ∈ indepSets H, ∑ v ∈ survVerts H J,
        ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I ∧ v ∉ I ∧ hcUnblocked H I v),
          (t ^ J.card * (1 - t) ^ (I.card - J.card)) *
            (hcProb H lam I * hcBirthProb lam v * (g (insert v I) - g I) ^ 2) := by
    refine Finset.sum_le_sum fun J hJ => ?_
    unfold hcDirichlet
    rw [Finset.mul_sum]
    rw [show (Finset.univ : Finset {u // u ∈ survVerts H J}) = (survVerts H J).attach from rfl]
    rw [← Finset.sum_attach (survVerts H J)]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold hcSiteEnergy
    rw [Finset.mul_sum]
    have hbij :
        ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I ∧ v.1 ∉ I ∧ hcUnblocked H I v.1),
          (t ^ J.card * (1 - t) ^ (I.card - J.card)) *
            (hcProb H lam I * hcBirthProb lam v.1 * (g (insert v.1 I) - g I) ^ 2) =
        ∑ K ∈ (indepSets (indGraph H J)).filter (fun K => v ∉ K ∧ hcUnblocked (indGraph H J) K v),
          (t ^ J.card * (1 - t) ^ ((liftIndep J K).card - J.card)) *
            (hcProb H lam (liftIndep J K) * hcBirthProb lam v.1 *
              (g (insert v.1 (liftIndep J K)) - g (liftIndep J K)) ^ 2) := by
      symm
      refine Finset.sum_bij (fun K _ => liftIndep J K) ?_ ?_ ?_ ?_
      · intro K hK
        rw [Finset.mem_filter] at hK ⊢
        refine ⟨liftIndep_mem_indepSets hJ hK.1, subset_liftIndep J K, ?_, ?_⟩
        · rw [mem_liftIndep_iff]; exact hK.2.1
        · rw [hcUnblocked_liftIndep_iff]; exact hK.2.2
      · intro K₁ _ K₂ _ hEq
        have := congrArg (projIndep H J) hEq
        simpa [projIndep_liftIndep] using this
      · intro I hI
        rw [Finset.mem_filter] at hI
        refine ⟨projIndep H J I, ?_, liftIndep_projIndep hI.1 hI.2.1⟩
        rw [Finset.mem_filter]
        refine ⟨projIndep_mem_indepSets J hI.1, ?_, ?_⟩
        · rw [← mem_liftIndep_iff J (projIndep H J I) v, liftIndep_projIndep hI.1 hI.2.1]
          exact hI.2.2.1
        · rw [← hcUnblocked_liftIndep_iff J (projIndep H J I) v, liftIndep_projIndep hI.1 hI.2.1]
          exact hI.2.2.2
      · intro _ _; rfl
    rw [hbij]
    refine Finset.sum_le_sum fun K _ => ?_
    dsimp only
    rw [liftIndep_insert]
    have hprob := thinW_mul_hcProb H hlam ht1 hJ K
    have hb : hcBirthProb (attLam H lam t J) v ≤ hcBirthProb lam v.1 := by
      unfold hcBirthProb attLam
      exact hcBirthProb_mono (mul_pos (by linarith) (hlam v.1)) (by nlinarith [hlam v.1])
    have hlhs_eq :
        thinW H lam t J *
          (hcProb (indGraph H J) (attLam H lam t J) K * hcBirthProb (attLam H lam t J) v *
            (g (insert v.1 (liftIndep J K)) - g (liftIndep J K)) ^ 2) =
        (hcProb H lam (liftIndep J K) * t ^ J.card *
          (1 - t) ^ ((liftIndep J K).card - J.card)) *
          hcBirthProb (attLam H lam t J) v *
          (g (insert v.1 (liftIndep J K)) - g (liftIndep J K)) ^ 2 := by
      rw [← hprob]; ring
    have hrhs_eq :
        (t ^ J.card * (1 - t) ^ ((liftIndep J K).card - J.card)) *
          (hcProb H lam (liftIndep J K) * hcBirthProb lam v.1 *
            (g (insert v.1 (liftIndep J K)) - g (liftIndep J K)) ^ 2) =
        (hcProb H lam (liftIndep J K) * t ^ J.card *
          (1 - t) ^ ((liftIndep J K).card - J.card)) *
          hcBirthProb lam v.1 *
          (g (insert v.1 (liftIndep J K)) - g (liftIndep J K)) ^ 2 := by ring
    rw [hlhs_eq, hrhs_eq]
    have hnn1 : 0 ≤ hcProb H lam (liftIndep J K) * t ^ J.card *
        (1 - t) ^ ((liftIndep J K).card - J.card) :=
      mul_nonneg (mul_nonneg (hcProb_nonneg H hlam _) (pow_nonneg ht0.le _))
        (pow_nonneg (by linarith) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hnn1) (sq_nonneg _)
  have hstep2 :
      ∑ J ∈ indepSets H, ∑ v ∈ survVerts H J,
        ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I ∧ v ∉ I ∧ hcUnblocked H I v),
          (t ^ J.card * (1 - t) ^ (I.card - J.card)) *
            (hcProb H lam I * hcBirthProb lam v * (g (insert v I) - g I) ^ 2) =
      hcDirichlet H lam g := by
    have h1 :
        ∑ J ∈ indepSets H, ∑ v ∈ survVerts H J,
          ∑ I ∈ (indepSets H).filter (fun I => J ⊆ I ∧ v ∉ I ∧ hcUnblocked H I v),
            (t ^ J.card * (1 - t) ^ (I.card - J.card)) *
              (hcProb H lam I * hcBirthProb lam v * (g (insert v I) - g I) ^ 2) =
        ∑ J ∈ indepSets H, ∑ v : U, ∑ I ∈ indepSets H,
          if v ∈ survVerts H J ∧ J ⊆ I ∧ v ∉ I ∧ hcUnblocked H I v then
            (t ^ J.card * (1 - t) ^ (I.card - J.card)) *
              (hcProb H lam I * hcBirthProb lam v * (g (insert v I) - g I) ^ 2)
          else 0 := by
      refine Finset.sum_congr rfl fun J _ => ?_
      simp_rw [Finset.sum_filter]
      rw [show survVerts H J = Finset.univ.filter (· ∈ survVerts H J) by ext; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ∈ survVerts H J <;> simp [hv]
    rw [h1, Finset.sum_comm]
    unfold hcDirichlet hcSiteEnergy
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I hI => ?_
    by_cases hvI : v ∉ I ∧ hcUnblocked H I v
    · rw [if_pos hvI]
      have hcongr :
          ∑ J ∈ indepSets H,
            (if v ∈ survVerts H J ∧ J ⊆ I ∧ v ∉ I ∧ hcUnblocked H I v then
              (t ^ J.card * (1 - t) ^ (I.card - J.card)) *
                (hcProb H lam I * hcBirthProb lam v * (g (insert v I) - g I) ^ 2)
             else 0) =
          ∑ J ∈ I.powerset,
            (t ^ J.card * (1 - t) ^ (I.card - J.card)) *
              (hcProb H lam I * hcBirthProb lam v * (g (insert v I) - g I) ^ 2) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext J
        simp only [Finset.mem_filter, Finset.mem_powerset, mem_survVerts_iff]
        constructor
        · rintro ⟨_, _, hJI, _⟩; exact hJI
        · intro hJI
          refine ⟨indepSets_subset hI hJI, ⟨fun hvJ => hvI.1 (hJI hvJ),
            fun u huJ => hvI.2 u (hJI huJ)⟩, hJI, hvI.1, hvI.2⟩
      rw [hcongr, ← Finset.sum_mul, sum_powerset_binomial]
      have h1t : t + (1 - t) = 1 := by ring
      rw [h1t, one_pow, one_mul]
    · rw [if_neg hvI]
      refine Finset.sum_eq_zero fun J _ => ?_
      split_ifs with h
      · exact absurd ⟨h.2.2.1, h.2.2.2⟩ hvI
      · rfl
  exact hstep1.trans_eq hstep2

/-- **Lemma 2.3 (Field-dynamics spectral gap from complete spectral independence)**:
For any finite simple graph `H` of maximum degree at most `Δ ≥ 1`, activities `0 < λ_v < 5 / Δ`,
and complete `C`-spectral independence (`0 ≤ C`) over all induced subgraphs and uniform
attenuations `t ∈ (0, 1]`, the unit-rate hard-core heat-bath Laplacian has spectral gap at least
`thetaParam C = (3 / 4) * 20 ^ (-(1 + C))`. -/
theorem hardCore_field_dynamics_gap (H : SimpleGraph U) [DecidableRel H.Adj]
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, H.degree v ≤ Δ)
    (C : ℝ) (hC : 0 ≤ C) {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v ∧ lam v < 5 / (Δ : ℝ))
    (hSI : ∀ (U' : Finset U) (t : ℝ), 0 < t → t ≤ 1 →
      ∀ r : {u // u ∈ U'},
        ∑ u ∈ Finset.univ.erase r,
          |hcInf (H.induce (U' : Set U)) (fun v => t * lam v.1) r u| ≤ C)
    (g : Finset U → ℝ) :
    thetaParam C * hcVar H lam g ≤ hcDirichlet H lam g := by
  have hlamPos : ∀ v, 0 < lam v := fun v => (hlam v).1
  -- Step 3a: Monotonicity of `Φ(t) = (1 - t)^{-(1 + C)} V(t)` on `[0, 19/20]`
  let Φ : ℝ → ℝ := fun t => (1 - t) ^ (-(1 + C)) * thinV H lam g t
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 (19 / 20)) := by
    refine ContinuousOn.mul ?_ (continuousOn_thinV H hlamPos g)
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht => ?_
    left
    linarith [ht.2]
  have hΦ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (19 / 20 : ℝ),
      ∃ d : ℝ, HasDerivAt Φ d t ∧ 0 ≤ d := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have h1t_pos : 0 < 1 - t := by linarith
    have hdV := hasDerivAt_thinV H hlamPos g ht0 ht1
    let v' : ℝ :=
      -(1 / (1 - t)) * ∑ J ∈ indepSets H, thinW H lam t J *
        ∑ v : {u // u ∈ survVerts H J},
          hcMarg (indGraph H J) (attLam H lam t J) v *
            (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2
    have hv'_ge : -((1 + C) / (1 - t)) * thinV H lam g t ≤ v' := by
      have hsum_le :
          ∑ J ∈ indepSets H, thinW H lam t J *
            ∑ v : {u // u ∈ survVerts H J},
              hcMarg (indGraph H J) (attLam H lam t J) v *
                (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2 ≤
          (1 + C) * thinV H lam g t := by
        rw [thinV_eq_sum_hcVar H hlamPos g ht1, Finset.mul_sum]
        refine Finset.sum_le_sum fun J hJ => ?_
        have hlamJ : ∀ v : {u // u ∈ survVerts H J}, 0 < attLam H lam t J v :=
          fun v => mul_pos h1t_pos (hlamPos v.1)
        have hSI_J := hSI (survVerts H J) (1 - t) h1t_pos (by linarith)
        have hpt := hcSI_weighted_sq_le_var (indGraph H J) hlamJ hC hSI_J
          (fun K => g (liftIndep J K))
        have hcongr :
            ∑ v : {u // u ∈ survVerts H J},
              hcMarg (indGraph H J) (attLam H lam t J) v *
                (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2 =
            ∑ v : {u // u ∈ survVerts H J},
              hcMarg (indGraph H J) (attLam H lam t J) v *
                (hcE (indGraph H J) (attLam H lam t J)
                    (fun K => if v ∈ K then g (liftIndep J K) else 0) /
                  hcMarg (indGraph H J) (attLam H lam t J) v -
                  hcE (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K))) ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [thinM_insert_eq H hlamPos g ht0 ht1 hJ v, thinM_eq_hcE H hlamPos g t hJ]
        rw [hcongr]
        have hWnn : 0 ≤ thinW H lam t J := (thinW_pos H hlamPos ht0 ht1 hJ).le
        calc
          thinW H lam t J *
              ∑ v : {u // u ∈ survVerts H J},
                hcMarg (indGraph H J) (attLam H lam t J) v *
                  (hcE (indGraph H J) (attLam H lam t J)
                      (fun K => if v ∈ K then g (liftIndep J K) else 0) /
                    hcMarg (indGraph H J) (attLam H lam t J) v -
                    hcE (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K))) ^ 2
              ≤ thinW H lam t J *
                  ((1 + C) * hcVar (indGraph H J) (attLam H lam t J)
                    (fun K => g (liftIndep J K))) :=
                mul_le_mul_of_nonneg_left hpt hWnn
          _ = (1 + C) * (thinW H lam t J *
                hcVar (indGraph H J) (attLam H lam t J) (fun K => g (liftIndep J K))) := by ring
      have hdiv : (1 / (1 - t)) *
          ∑ J ∈ indepSets H, thinW H lam t J *
            ∑ v : {u // u ∈ survVerts H J},
              hcMarg (indGraph H J) (attLam H lam t J) v *
                (thinM H lam g t (insert v.1 J) - thinM H lam g t J) ^ 2 ≤
          (1 / (1 - t)) * ((1 + C) * thinV H lam g t) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one h1t_pos.le)
      dsimp only [v']
      have hrew : (1 / (1 - t)) * ((1 + C) * thinV H lam g t) =
          ((1 + C) / (1 - t)) * thinV H lam g t := by ring
      linarith
    have hd_pow : HasDerivAt (fun s : ℝ => (1 - s) ^ (-(1 + C)))
        (((1 + C) / (1 - t)) * (1 - t) ^ (-(1 + C))) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := hasDerivAt_one_sub t
      have h2 : HasDerivAt (fun x : ℝ => x ^ (-(1 + C)))
          (-(1 + C) * (1 - t) ^ (-(1 + C) - 1)) (1 - t) :=
        Real.hasDerivAt_rpow_const (Or.inl h1t_pos.ne')
      have hcomp : HasDerivAt (fun s : ℝ => (1 - s) ^ (-(1 + C)))
          (-(1 + C) * (1 - t) ^ (-(1 + C) - 1) * (-1)) t :=
        h2.comp t h1
      have hpow_eq : -(1 + C) * (1 - t) ^ (-(1 + C) - 1) * (-1) =
          ((1 + C) / (1 - t)) * (1 - t) ^ (-(1 + C)) := by
        rw [Real.rpow_sub_one h1t_pos.ne']
        ring
      rwa [hpow_eq] at hcomp
    have hdΦ : HasDerivAt Φ
        (((1 + C) / (1 - t)) * (1 - t) ^ (-(1 + C)) * thinV H lam g t +
          (1 - t) ^ (-(1 + C)) * v') t :=
      hd_pow.fun_mul hdV
    refine ⟨((1 + C) / (1 - t)) * (1 - t) ^ (-(1 + C)) * thinV H lam g t +
        (1 - t) ^ (-(1 + C)) * v', hdΦ, ?_⟩
    have hrpow_pos : 0 < (1 - t) ^ (-(1 + C)) := Real.rpow_pos_of_pos h1t_pos _
    have hfact : ((1 + C) / (1 - t)) * (1 - t) ^ (-(1 + C)) * thinV H lam g t +
        (1 - t) ^ (-(1 + C)) * v' =
        (1 - t) ^ (-(1 + C)) * (v' + ((1 + C) / (1 - t)) * thinV H lam g t) := by ring
    rw [hfact]
    exact mul_nonneg hrpow_pos.le (by linarith)
  have hΦ_mono : MonotoneOn Φ (Set.Icc 0 (19 / 20)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (19 / 20)) hΦ_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, hd, _⟩ := hΦ_deriv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hdn⟩ := hΦ_deriv t ht
      rwa [hd.deriv]
  have hΦ_le : Φ 0 ≤ Φ (19 / 20) :=
    hΦ_mono (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
      (by norm_num)
  have hΦ0 : Φ 0 = hcVar H lam g := by
    dsimp only [Φ]
    rw [sub_zero, Real.one_rpow, one_mul, thinV_zero H hlamPos g]
  have hΦ19 : Φ (19 / 20) = (20 : ℝ) ^ (1 + C) * thinV H lam g (19 / 20) := by
    dsimp only [Φ]
    have h1 : (1 - (19 / 20 : ℝ)) ^ (-(1 + C)) = (20 : ℝ) ^ (1 + C) := by
      have hsub : (1 - (19 / 20 : ℝ)) = (20 : ℝ)⁻¹ := by norm_num
      rw [hsub, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 20), ← Real.rpow_neg (by norm_num),
        neg_neg]
    rw [h1]
  have hV19_ge : (20 : ℝ) ^ (-(1 + C)) * hcVar H lam g ≤ thinV H lam g (19 / 20) := by
    rw [hΦ0, hΦ19] at hΦ_le
    have hmul := mul_le_mul_of_nonneg_left hΦ_le
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 20) (-(1 + C))).le
    have hcancel : (20 : ℝ) ^ (-(1 + C)) * ((20 : ℝ) ^ (1 + C) * thinV H lam g (19 / 20)) =
        thinV H lam g (19 / 20) := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 20), neg_add_cancel,
        Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  -- Step 3b: Apply Step 1 (`hardCore_subcritical_gap`) at `t = 19 / 20`
  have hV19_le : (3 / 4 : ℝ) * thinV H lam g (19 / 20) ≤ hcDirichlet H lam g := by
    rw [thinV_eq_sum_hcVar H hlamPos g (by norm_num : (19 / 20 : ℝ) < 1), Finset.mul_sum]
    have hstep1 :
        ∑ J ∈ indepSets H, (3 / 4 : ℝ) * (thinW H lam (19 / 20) J *
          hcVar (indGraph H J) (attLam H lam (19 / 20) J) (fun K => g (liftIndep J K))) ≤
        ∑ J ∈ indepSets H, thinW H lam (19 / 20) J *
          hcDirichlet (indGraph H J) (attLam H lam (19 / 20) J) (fun K => g (liftIndep J K)) := by
      refine Finset.sum_le_sum fun J hJ => ?_
      have hdegJ : ∀ v : {u // u ∈ survVerts H J}, (indGraph H J).degree v ≤ Δ :=
        fun v => (indGraph_degree_le H (survVerts H J) v).trans (hdeg v.1)
      have hlamJ : ∀ v : {u // u ∈ survVerts H J},
          0 < attLam H lam (19 / 20) J v ∧ attLam H lam (19 / 20) J v ≤ 1 / (4 * (Δ : ℝ)) := by
        intro v
        dsimp only [attLam]
        constructor
        · exact mul_pos (by norm_num) (hlamPos v.1)
        · have hv := (hlam v.1).2
          have h1 : (1 - (19 / 20 : ℝ)) * lam v.1 ≤ (1 / 20 : ℝ) * (5 / (Δ : ℝ)) := by
            nlinarith
          have h2 : (1 / 20 : ℝ) * (5 / (Δ : ℝ)) = 1 / (4 * (Δ : ℝ)) := by ring
          linarith
      have hgap := hardCore_subcritical_gap (indGraph H J) Δ hΔ hdegJ hlamJ
        (fun K => g (liftIndep J K))
      have hWnn : 0 ≤ thinW H lam (19 / 20) J :=
        (thinW_pos H hlamPos (by norm_num) (by norm_num) hJ).le
      calc
        (3 / 4 : ℝ) * (thinW H lam (19 / 20) J *
            hcVar (indGraph H J) (attLam H lam (19 / 20) J) (fun K => g (liftIndep J K)))
            = thinW H lam (19 / 20) J * ((3 / 4 : ℝ) *
                hcVar (indGraph H J) (attLam H lam (19 / 20) J) (fun K => g (liftIndep J K))) := by
              ring
        _ ≤ thinW H lam (19 / 20) J *
              hcDirichlet (indGraph H J) (attLam H lam (19 / 20) J)
                (fun K => g (liftIndep J K)) :=
              mul_le_mul_of_nonneg_left hgap hWnn
    exact hstep1.trans
      (sum_thinW_hcDirichlet_le H hlamPos g (by norm_num) (by norm_num))
  -- Combine Step 3a and Step 3b
  unfold thetaParam
  calc
    (3 / 4 : ℝ) * (20 : ℝ) ^ (-(1 + C)) * hcVar H lam g
        = (3 / 4 : ℝ) * ((20 : ℝ) ^ (-(1 + C)) * hcVar H lam g) := by ring
    _ ≤ (3 / 4 : ℝ) * thinV H lam g (19 / 20) :=
          mul_le_mul_of_nonneg_left hV19_ge (by norm_num)
    _ ≤ hcDirichlet H lam g := hV19_le

end FieldDynamics

end ColoringFiveQuarters
