import ColoringFiveQuarters.Defs
import ColoringFiveQuarters.HardCoreSAW
import ColoringFiveQuarters.HardCoreGap
import ColoringFiveQuarters.StarOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exact-Mean Capped Ghost-Color Lift (Lemma 4.2)

This file formalizes Section 4.2 (Lemma 4.2) of the paper:
- `C2Param`: the numerical constant `2 * 10^8`.
- `fiber_hc_gap`: uniform spectral gap `thetaParam C_hc` on every induced subgraph
  of a padded graph under the static activity cap `Λcap`.
- `hcPoisson` and `hc_density_shift`: the Poisson equation `H h = g - ν(g)` and
  local density-shift estimate without appealing to the spectral theorem.
- `liftFc`: the exact-mean capped ghost-color lift `f_c(σ) = E[m_η | π_η(I) = σ]`.
- `ghost_color_lift`: Lemma 4.2 establishing displacement, good-vertex vanishing,
  bad-vertex mean energy, and variance sensitivity bounds.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

/-! ### Section 1: Constants and Basic Elementary Inequalities -/

section Constants

/-- Numerical constant `C_2 = 2 * 10^8` in Lemma 4.2. -/
noncomputable def C2Param : ℝ := 200000000

lemma C_hc_nonneg : (0 : ℝ) ≤ C_hc := by
  unfold C_hc; norm_num

lemma thetaParam_pos (C : ℝ) : 0 < thetaParam C := by
  unfold thetaParam
  positivity

lemma thetaParam_lt_one {C : ℝ} (hC : 0 ≤ C) : thetaParam C < 1 := by
  unfold thetaParam
  have hpow : (20 : ℝ) ^ (-(1 + C)) ≤ (20 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_zero] at hpow
  linarith

/-- Finite Jensen's inequality for probability weights. -/
lemma sq_sum_mul_le_sum_mul_sq {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ ∑ i ∈ s, w i * (x i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * x i)
  have hlhs : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * x i) = ∑ i ∈ s, w i * x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hr1 : ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = 1 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have hr2 : ∑ i ∈ s, (Real.sqrt (w i) * x i) ^ 2 = ∑ i ∈ s, w i * (x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hlhs, hr1, hr2, one_mul] at hcs
  exact hcs

/-- Pairwise difference formula for uniform variance over a nonempty `Finset`. -/
lemma sum_sq_sub_avg_eq_half_pair {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (φ : α → ℝ) :
    (∑ b ∈ S, (φ b - (∑ b' ∈ S, φ b') / (S.card : ℝ)) ^ 2) / (S.card : ℝ) =
      (∑ b₁ ∈ S, ∑ b₂ ∈ S.erase b₁, (φ b₁ - φ b₂) ^ 2) / (2 * (S.card : ℝ) ^ 2) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
  set μ := (∑ b' ∈ S, φ b') / (S.card : ℝ)
  have hdiag :
      ∑ b₁ ∈ S, ∑ b₂ ∈ S.erase b₁, (φ b₁ - φ b₂) ^ 2 =
        ∑ b₁ ∈ S, ∑ b₂ ∈ S, (φ b₁ - φ b₂) ^ 2 := by
    refine Finset.sum_congr rfl fun b₁ hb₁ => ?_
    rw [← Finset.add_sum_erase _ _ hb₁, sub_self, zero_pow two_ne_zero, zero_add]
  rw [hdiag]
  have hexp1 :
      ∑ b₁ ∈ S, ∑ b₂ ∈ S, (φ b₁ - φ b₂) ^ 2 =
        2 * (S.card : ℝ) * (∑ b ∈ S, (φ b) ^ 2) - 2 * (∑ b ∈ S, φ b) ^ 2 := by
    have h1 :
        ∑ b₁ ∈ S, ∑ b₂ ∈ S, (φ b₁ - φ b₂) ^ 2 =
          ∑ b₁ ∈ S, ∑ b₂ ∈ S, ((φ b₁) ^ 2 - 2 * φ b₁ * φ b₂ + (φ b₂) ^ 2) :=
      Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
    rw [h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hfirst : ∑ b₁ ∈ S, (S.card : ℝ) * (φ b₁) ^ 2 = (S.card : ℝ) * ∑ b ∈ S, (φ b) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have hcross : ∑ b₁ ∈ S, (2 * φ b₁) * (∑ b₂ ∈ S, φ b₂) = 2 * (∑ b ∈ S, φ b) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, sq]
    rw [hfirst, hcross]
    ring
  have hexp2 :
      ∑ b ∈ S, (φ b - μ) ^ 2 = (∑ b ∈ S, (φ b) ^ 2) - (∑ b ∈ S, φ b) ^ 2 / (S.card : ℝ) := by
    have h1 : ∑ b ∈ S, (φ b - μ) ^ 2 = ∑ b ∈ S, ((φ b) ^ 2 - 2 * μ * φ b + μ ^ 2) :=
      Finset.sum_congr rfl fun b _ => by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    dsimp [μ]
    field_simp [hcard_ne]
    ring
  rw [hexp1, hexp2]
  field_simp [hcard_ne]

/-- Numerical bound `20 * exp(25/2) / (24/100)^2 ≤ C2Param`. -/
lemma exp_25_div_2_bound :
    20 * Real.exp (25 / 2 : ℝ) / ((24 / 100 : ℝ) ^ 2) ≤ C2Param := by
  have hexp1 : Real.exp 1 < (272 / 100 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp13 : Real.exp (25 / 2 : ℝ) ≤ (272 / 100 : ℝ) ^ 13 := by
    have hle : Real.exp (25 / 2 : ℝ) ≤ Real.exp (13 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hnat : Real.exp (13 : ℝ) = (Real.exp 1) ^ 13 := by
      have h := Real.exp_nat_mul (1 : ℝ) 13
      simp only [mul_one, Nat.cast_ofNat] at h
      exact h
    have hpow : (Real.exp 1) ^ 13 ≤ (272 / 100 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp1.le 13
    linarith
  unfold C2Param
  have hnum : 20 * (272 / 100 : ℝ) ^ 13 / ((24 / 100 : ℝ) ^ 2) ≤ 200000000 := by
    norm_num
  have hdiv :
      20 * Real.exp (25 / 2 : ℝ) / ((24 / 100 : ℝ) ^ 2) ≤
        20 * (272 / 100 : ℝ) ^ 13 / ((24 / 100 : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  linarith

/-- Scalar ratio bound for capped activities `min(1/(a-1), Λ) / min(1/(a'-1), Λ)`
when `a, a' ≥ s₀ > 1` and `|a - a'| ≤ 1`. -/
lemma min_inv_ratio_bounds {a a' s₀ Λ : ℝ} (hs₀ : 1 < s₀)
    (ha : s₀ ≤ a) (ha' : s₀ ≤ a') (hdiff : |a - a'| ≤ 1) (hΛ : 0 < Λ) :
    let r := min (1 / (a - 1)) Λ / min (1 / (a' - 1)) Λ
    Real.exp (-(1 / (s₀ - 1))) ≤ r ∧ r ≤ Real.exp (1 / (s₀ - 1)) ∧ |r - 1| ≤ 1 / (s₀ - 1) := by
  have hs1 : 0 < s₀ - 1 := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have ha'1 : 0 < a' - 1 := by linarith
  have hma_pos : 0 < min (1 / (a - 1)) Λ := lt_min (one_div_pos.mpr ha1) hΛ
  have hma'_pos : 0 < min (1 / (a' - 1)) Λ := lt_min (one_div_pos.mpr ha'1) hΛ
  have hupper_gen : ∀ x y : ℝ, s₀ ≤ x → s₀ ≤ y → |x - y| ≤ 1 →
      min (1 / (x - 1)) Λ / min (1 / (y - 1)) Λ ≤ 1 + 1 / (s₀ - 1) := by
    intro x y hx hy hxy
    have hx1 : 0 < x - 1 := by linarith
    have hy1 : 0 < y - 1 := by linarith
    have hm1 : 0 < min (1 / (y - 1)) Λ := lt_min (one_div_pos.mpr hy1) hΛ
    have hxy_ub : y - 1 ≤ (x - 1) + 1 := by
      have := (abs_le.mp hxy).1
      linarith
    rw [div_le_iff₀ hm1]
    by_cases hcase : 1 / (y - 1) ≤ Λ
    · rw [min_eq_left hcase]
      calc
        min (1 / (x - 1)) Λ ≤ 1 / (x - 1) := min_le_left _ _
        _ ≤ (1 + 1 / (s₀ - 1)) * (1 / (y - 1)) := by
            have h1 : (y - 1) / (x - 1) ≤ 1 + 1 / (s₀ - 1) := by
              calc
                (y - 1) / (x - 1) ≤ ((x - 1) + 1) / (x - 1) :=
                  div_le_div_of_nonneg_right hxy_ub hx1.le
                _ = 1 + 1 / (x - 1) := by field_simp [hx1.ne']
                _ ≤ 1 + 1 / (s₀ - 1) := by gcongr
            rw [mul_one_div, div_le_div_iff₀ hx1 hy1, one_mul]
            exact (div_le_iff₀ hx1).mp h1
    · push Not at hcase
      rw [min_eq_right hcase.le]
      calc
        min (1 / (x - 1)) Λ ≤ Λ := min_le_right _ _
        _ ≤ (1 + 1 / (s₀ - 1)) * Λ := by
            have : 0 ≤ (1 / (s₀ - 1)) * Λ := by positivity
            linarith
  have hru : min (1 / (a - 1)) Λ / min (1 / (a' - 1)) Λ ≤ 1 + 1 / (s₀ - 1) :=
    hupper_gen a a' ha ha' hdiff
  have hru_inv : min (1 / (a' - 1)) Λ / min (1 / (a - 1)) Λ ≤ 1 + 1 / (s₀ - 1) :=
    hupper_gen a' a ha' ha (by rwa [abs_sub_comm])
  have hexp_hi : 1 + 1 / (s₀ - 1) ≤ Real.exp (1 / (s₀ - 1)) := by
    have := Real.add_one_le_exp (1 / (s₀ - 1))
    linarith
  have hpos_r : 0 < min (1 / (a - 1)) Λ / min (1 / (a' - 1)) Λ := div_pos hma_pos hma'_pos
  have h1p_pos : 0 < 1 + 1 / (s₀ - 1) := by positivity
  have hrl_inv : (1 + 1 / (s₀ - 1))⁻¹ ≤ min (1 / (a - 1)) Λ / min (1 / (a' - 1)) Λ := by
    have h := inv_anti₀ (div_pos hma'_pos hma_pos) hru_inv
    rwa [inv_div] at h
  have hrl_exp : Real.exp (-(1 / (s₀ - 1))) ≤ min (1 / (a - 1)) Λ / min (1 / (a' - 1)) Λ := by
    rw [Real.exp_neg]
    exact (inv_anti₀ h1p_pos hexp_hi).trans hrl_inv
  have hrl_lin : 1 - 1 / (s₀ - 1) ≤ min (1 / (a - 1)) Λ / min (1 / (a' - 1)) Λ := by
    have hstep : 1 - 1 / (s₀ - 1) ≤ (1 + 1 / (s₀ - 1))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1p_pos]
      nlinarith [sq_nonneg (1 / (s₀ - 1))]
    exact hstep.trans hrl_inv
  refine ⟨hrl_exp, hru.trans hexp_hi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Constants

/-! ### Section 2: Graph Isomorphism Invariance, Fiber Spectral Gap, and Poisson Equation -/

section FiberGapAndPoisson

variable {U U₁ U₂ : Type*} [Fintype U] [DecidableEq U]
variable [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂]

/-- Image of an independent set under a graph isomorphism is an independent set. -/
private lemma map_mem_indepSets_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) {I : Finset U₁}
    (hI : I ∈ indepSets H₁) :
    I.map e.toEquiv.toEmbedding ∈ indepSets H₂ := by
  rw [mem_indepSets_iff] at hI ⊢
  intro u hu v hv hadj
  rw [Finset.mem_map] at hu hv
  rcases hu with ⟨u', hu', rfl⟩
  rcases hv with ⟨v', hv', rfl⟩
  exact hI u' hu' v' hv' ((e.map_rel_iff).mp hadj)

/-- Preimage of an independent set under a graph isomorphism is an independent set. -/
private lemma map_symm_mem_indepSets_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) {J : Finset U₂}
    (hJ : J ∈ indepSets H₂) :
    J.map e.symm.toEquiv.toEmbedding ∈ indepSets H₁ :=
  map_mem_indepSets_of_iso e.symm hJ

omit [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂] in
/-- `hcWeight` is preserved under a graph isomorphism. -/
private lemma hcWeight_map_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) (I : Finset U₁) :
    hcWeight (fun u => lam₂ (e u)) I = hcWeight lam₂ (I.map e.toEquiv.toEmbedding) := by
  unfold hcWeight
  rw [Finset.prod_map]
  rfl

omit [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂] in
private lemma map_symm_map_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : H₁ ≃g H₂) (J : Finset U₂) :
    (J.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = J := by
  have hcomp : e.symm.toEquiv.toEmbedding.trans e.toEquiv.toEmbedding =
      Function.Embedding.refl U₂ := by
    ext x
    exact e.apply_symm_apply x
  rw [Finset.map_map, hcomp, Finset.map_refl]

omit [Fintype U₁] [DecidableEq U₁] [Fintype U₂] [DecidableEq U₂] in
private lemma mem_map_iso_iff {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : H₁ ≃g H₂) (I : Finset U₁) (v : U₁) :
    e v ∈ I.map e.toEquiv.toEmbedding ↔ v ∈ I := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨u, hu, hEq⟩
    exact (e.injective hEq) ▸ hu
  · intro h
    exact Finset.mem_map.mpr ⟨v, h, rfl⟩

/-- `hcZ` is preserved under a graph isomorphism. -/
private lemma hcZ_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) :
    hcZ H₁ (fun u => lam₂ (e u)) = hcZ H₂ lam₂ := by
  unfold hcZ
  refine Finset.sum_bij (fun I _ => I.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro I hI; exact map_mem_indepSets_of_iso e hI
  · intro I₁ _ I₂ _ hEq; exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro J hJ
    exact ⟨J.map e.symm.toEquiv.toEmbedding, map_symm_mem_indepSets_of_iso e hJ,
      map_symm_map_iso e J⟩
  · intro I _; exact hcWeight_map_iso e lam₂ I

/-- `hcProb` is preserved under a graph isomorphism. -/
private lemma hcProb_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) (I : Finset U₁) :
    hcProb H₁ (fun u => lam₂ (e u)) I = hcProb H₂ lam₂ (I.map e.toEquiv.toEmbedding) := by
  unfold hcProb
  rw [hcWeight_map_iso e lam₂ I, hcZ_eq_of_iso e lam₂]

/-- `hcE` is preserved under a graph isomorphism. -/
private lemma hcE_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ)
    (g : Finset U₂ → ℝ) :
    hcE H₁ (fun u => lam₂ (e u)) (fun I => g (I.map e.toEquiv.toEmbedding)) = hcE H₂ lam₂ g := by
  unfold hcE
  refine Finset.sum_bij (fun I _ => I.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro I hI; exact map_mem_indepSets_of_iso e hI
  · intro I₁ _ I₂ _ hEq; exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro J hJ
    exact ⟨J.map e.symm.toEquiv.toEmbedding, map_symm_mem_indepSets_of_iso e hJ,
      map_symm_map_iso e J⟩
  · intro I _; rw [hcProb_eq_of_iso e lam₂ I]

/-- `hcMarg` is preserved under a graph isomorphism. -/
private lemma hcMarg_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) (v : U₁) :
    hcMarg H₁ (fun u => lam₂ (e u)) v = hcMarg H₂ lam₂ (e v) := by
  unfold hcMarg
  rw [← hcE_eq_of_iso e lam₂ (fun J => if e v ∈ J then 1 else 0)]
  refine hcE_congr H₁ _ fun I _ => ?_
  simp only [mem_map_iso_iff]

/-- `hcInf` is preserved under a graph isomorphism. -/
private lemma hcInf_eq_of_iso {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) (lam₂ : U₂ → ℝ) (r u : U₁) :
    hcInf H₁ (fun v => lam₂ (e v)) r u = hcInf H₂ lam₂ (e r) (e u) := by
  unfold hcInf
  by_cases hru : r = u
  · subst hru; simp
  · have heru : e r ≠ e u := fun h => hru (e.injective h)
    rw [if_neg hru, if_neg heru, hcMarg_eq_of_iso e lam₂ r]
    have h1 :
        hcE H₁ (fun v => lam₂ (e v)) (fun I => if r ∈ I ∧ u ∈ I then 1 else 0) =
          hcE H₂ lam₂ (fun J => if e r ∈ J ∧ e u ∈ J then 1 else 0) := by
      rw [← hcE_eq_of_iso e lam₂ (fun J => if e r ∈ J ∧ e u ∈ J then 1 else 0)]
      exact hcE_congr H₁ _ fun I _ => by simp only [mem_map_iso_iff]
    have h2 :
        hcE H₁ (fun v => lam₂ (e v)) (fun I => if r ∉ I ∧ u ∈ I then 1 else 0) =
          hcE H₂ lam₂ (fun J => if e r ∉ J ∧ e u ∈ J then 1 else 0) := by
      rw [← hcE_eq_of_iso e lam₂ (fun J => if e r ∉ J ∧ e u ∈ J then 1 else 0)]
      exact hcE_congr H₁ _ fun I _ => by simp only [mem_map_iso_iff]
    rw [h1, h2]

/-- Degree in an induced subgraph is at most the degree in the ambient graph. -/
private lemma degree_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V) (u : {v // v ∈ S}) :
    (F.induce (S : Set V)).degree u ≤ F.degree u.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub :
      ((F.induce (S : Set V)).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        F.neighborFinset u.1 := by
    intro w hw
    rw [Finset.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  calc
    ((F.induce (S : Set V)).neighborFinset u).card
        = (((F.induce (S : Set V)).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
          (Finset.card_map _).symm
    _ ≤ (F.neighborFinset u.1).card := Finset.card_le_card hsub

/-- **Uniform fiber hard-core spectral gap**: every induced subgraph `F[U]` of a padded graph `F`
with positive activities bounded by `Λcap` satisfies the Poincaré inequality with gap `thetaParam C_hc`. -/
theorem fiber_hc_gap {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    (U : Finset V) (lam : {u // u ∈ U} → ℝ)
    (hlam : ∀ u, 0 < lam u ∧ lam u ≤ Λcap F Δ u.1)
    (g : Finset {u // u ∈ U} → ℝ) :
    thetaParam C_hc * hcVar (F.induce (U : Set V)) lam g ≤
      hcDirichlet (F.induce (U : Set V)) lam g := by
  let H := F.induce (U : Set V)
  have hdegH : ∀ v : {u // u ∈ U}, H.degree v ≤ Δ :=
    fun v => (degree_induce_le F U v).trans (hdeg v.1)
  have hlam5 : ∀ v : {u // u ∈ U}, 0 < lam v ∧ lam v < 5 / (Δ : ℝ) := fun v =>
    ⟨(hlam v).1, (hlam v).2.trans_lt (Λcap_bounds F Δ hΔ hdeg v.1).2⟩
  refine hardCore_field_dynamics_gap H Δ hΔ hdegH C_hc C_hc_nonneg hlam5 ?_ g
  intro U' t ht0 ht1 r
  let U'' : Finset V := U'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hU'' : U''.Nonempty := ⟨r.1.1, Finset.mem_map.mpr ⟨r.1, r.2, rfl⟩⟩
  have hmemU : ∀ w : {x // x ∈ U''}, w.1 ∈ U := by
    intro w
    rcases Finset.mem_map.mp w.2 with ⟨x, _, hEq⟩
    exact hEq ▸ x.2
  have hmemU' : ∀ w : {x // x ∈ U''}, ⟨w.1, hmemU w⟩ ∈ U' := by
    intro w
    rcases Finset.mem_map.mp w.2 with ⟨x, hx, hEq⟩
    have hxEq : x = ⟨w.1, hmemU w⟩ := Subtype.ext hEq
    exact hxEq ▸ hx
  let eEquiv : {x : {u // u ∈ U} // x ∈ U'} ≃ {w : V // w ∈ U''} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun w => ⟨⟨w.1, hmemU w⟩, hmemU' w⟩
      left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun w => by apply Subtype.ext; rfl }
  let eIso : H.induce (U' : Set {u // u ∈ U}) ≃g F.induce (U'' : Set V) :=
    { toEquiv := eEquiv
      map_rel_iff' := by intro a b; rfl }
  let lam'' : {w // w ∈ U''} → ℝ := fun w => t * lam ⟨w.1, hmemU w⟩
  have hlam'' : ∀ w : {w // w ∈ U''}, 0 < lam'' w ∧ lam'' w ≤ Λcap F Δ w.1 := by
    intro w
    have hw := hlam ⟨w.1, hmemU w⟩
    refine ⟨mul_pos ht0 hw.1, ?_⟩
    calc
      t * lam ⟨w.1, hmemU w⟩ ≤ 1 * lam ⟨w.1, hmemU w⟩ :=
        mul_le_mul_of_nonneg_right ht1 hw.1.le
      _ = lam ⟨w.1, hmemU w⟩ := one_mul _
      _ ≤ Λcap F Δ w.1 := hw.2
  refine Eq.trans_le ?_ (hardCore_complete_SI F Δ hΔ hdeg hpad U'' hU'' lam'' hlam'' (eIso r))
  refine Finset.sum_bij (fun u _ => eIso u) ?_ ?_ ?_ ?_
  · intro u hu
    have hne : u ≠ r := (Finset.mem_erase.mp hu).1
    exact Finset.mem_erase.mpr ⟨fun h => hne (eIso.injective h), Finset.mem_univ _⟩
  · intro u₁ _ u₂ _ h; exact eIso.injective h
  · intro w hw
    have hne : w ≠ eIso r := (Finset.mem_erase.mp hw).1
    refine ⟨eIso.symm w, Finset.mem_erase.mpr ⟨fun h => hne (by rw [← h, eIso.apply_symm_apply]),
      Finset.mem_univ _⟩, eIso.apply_symm_apply w⟩
  · intro u _
    exact congrArg abs (hcInf_eq_of_iso eIso lam'' r u)

/-- Death representation of single-site hard-core Dirichlet energy `hcSiteEnergy`. -/
lemma hcSiteEnergy_eq_death (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (v : U) (g : Finset U → ℝ) :
    hcSiteEnergy H lam v g =
      ∑ I ∈ (indepSets H).filter (fun I => v ∈ I),
        hcProb H lam I * (1 - hcBirthProb lam v) * (g I - g (I.erase v)) ^ 2 := by
  rw [sum_indep_mem_eq_sum_indep_ubl H v]
  unfold hcSiteEnergy
  refine Finset.sum_congr rfl fun I hI => ?_
  have hv : v ∉ I := (Finset.mem_filter.mp hI).2.1
  rw [Finset.erase_insert hv, hcProb_insert_mul_one_sub_birth H hlam hv]

/-- Orthogonal variance decomposition for shifted expectations:
`E_ν[((g₁ - E_ν g₁) - (g₂ - m₂))²] = Var_ν(g₁ - g₂) + (m₂ - E_ν g₂)²`. -/
lemma hcE_sq_sub_mean_eq_var_add_sq (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g₁ g₂ : Finset U → ℝ) (m₂ : ℝ) :
    hcE H lam (fun I => ((g₁ I - hcE H lam g₁) - (g₂ I - m₂)) ^ 2) =
      hcVar H lam (fun I => g₁ I - g₂ I) + (m₂ - hcE H lam g₂) ^ 2 := by
  set d : Finset U → ℝ := fun I => g₁ I - g₂ I
  set μ := hcE H lam d
  set c := m₂ - hcE H lam g₂
  have hμ : μ = hcE H lam g₁ - hcE H lam g₂ := hcE_sub H lam g₁ g₂
  have hfun :
      (fun I => ((g₁ I - hcE H lam g₁) - (g₂ I - m₂)) ^ 2) =
        (fun I => (d I - μ) ^ 2 + (2 * c) * (d I - μ) + c ^ 2) := by
    ext I; dsimp only [d, c]; rw [hμ]; ring
  rw [hfun, hcE_add, hcE_add, hcE_smul, hcE_const H hlam]
  have hzero : hcE H lam (fun I => d I - μ) = 0 := by
    rw [hcE_sub, hcE_const H hlam, sub_self]
  rw [hzero, mul_zero, add_zero]
  rfl

/-- Existence of a mean-zero solution to the Poisson equation `H h = g - ν(g)`. -/
lemma exists_hcLap_eq_sub_mean (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) :
    ∃ h : Finset U → ℝ,
      hcE H lam h = 0 ∧ ∀ I ∈ indepSets H, hcLap H lam h I = g I - hcE H lam g := by
  let W : Submodule ℝ ({I : Finset U // I ∈ indepSets H} → ℝ) :=
    { carrier := {u | hcE H lam (extIndep H u) = 0}
      zero_mem' := by
        show hcE H lam (extIndep H 0) = 0
        have : hcE H lam (extIndep H 0) = hcE H lam (fun _ => 0) :=
          hcE_congr H lam fun I hI => by simp [extIndep, hI]
        rw [this, hcE_const H hlam]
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
          rw [h1, hcE_hcLap H hlam]⟩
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
      rw [← hcInner_hcLap_self H hlam]
      unfold hcInner
      have h1 : hcE H lam (fun I => extIndep H u.1 I * hcLap H lam (extIndep H u.1) I) =
          hcE H lam (fun _ => 0) :=
        hcE_congr H lam fun I hI => by simp [hzero I hI]
      rw [h1, hcE_const H hlam]
    have hconst := hcDirichlet_eq_zero_const H hlam hdir
    have hu0 : hcE H lam (extIndep H u.1) = 0 := u.2
    have hmean : extIndep H u.1 ∅ = 0 := by
      have h1 : hcE H lam (extIndep H u.1) = hcE H lam (fun _ => extIndep H u.1 ∅) :=
        hcE_congr H lam hconst
      rw [hcE_const H hlam] at h1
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
      rw [hcE_sub, hcE_const H hlam, sub_self]⟩
  obtain ⟨x, hx⟩ := hLsurj y
  refine ⟨extIndep H x.1, x.2, fun I hI => ?_⟩
  have h1 := congrFun (congrArg Subtype.val hx) ⟨I, hI⟩
  simpa [L, y, g0, extIndep, hI] using h1

/-- Canonical Poisson solution `h` solving `H h = g - ν(g)` with `ν(h) = 0` when `lam > 0`. -/
noncomputable def hcPoisson (H : SimpleGraph U) [DecidableRel H.Adj] (lam : U → ℝ)
    (g : Finset U → ℝ) : Finset U → ℝ :=
  if hlam : ∀ v, 0 < lam v then
    Classical.choose (exists_hcLap_eq_sub_mean H hlam g)
  else fun _ => 0

lemma hcE_hcPoisson (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) :
    hcE H lam (hcPoisson H lam g) = 0 := by
  unfold hcPoisson
  rw [dif_pos hlam]
  exact (Classical.choose_spec (exists_hcLap_eq_sub_mean H hlam g)).1

lemma hcLap_hcPoisson (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) {I : Finset U} (hI : I ∈ indepSets H) :
    hcLap H lam (hcPoisson H lam g) I = g I - hcE H lam g := by
  unfold hcPoisson
  rw [dif_pos hlam]
  exact (Classical.choose_spec (exists_hcLap_eq_sub_mean H hlam g)).2 I hI

/-- Elementary Dirichlet energy bound for the Poisson solution: `E(h) ≤ θ⁻² E(g)` without
the spectral theorem. -/
lemma hcDirichlet_hcPoisson_le (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) {θ : ℝ} (hθ : 0 < θ)
    (hgap : ∀ f : Finset U → ℝ, θ * hcVar H lam f ≤ hcDirichlet H lam f)
    (g : Finset U → ℝ) :
    hcDirichlet H lam (hcPoisson H lam g) ≤ (1 / θ ^ 2) * hcDirichlet H lam g := by
  set h := hcPoisson H lam g
  set g0 : Finset U → ℝ := fun I => g I - hcE H lam g
  have hDir_eq : hcDirichlet H lam h = hcInner H lam h g0 := by
    rw [← hcInner_hcLap_self H hlam h]
    unfold hcInner
    exact hcE_congr H lam fun I hI => by rw [hcLap_hcPoisson H hlam g hI]
  have hvar_h : hcVar H lam h = hcNormSq H lam h := by
    unfold hcVar hcNormSq hcInner
    rw [hcE_hcPoisson H hlam g]
    exact hcE_congr H lam fun I _ => by ring
  have hvar_g : hcVar H lam g = hcNormSq H lam g0 := by
    unfold hcVar hcNormSq hcInner
    exact hcE_congr H lam fun I _ => by ring
  have hcs : (hcDirichlet H lam h) ^ 2 ≤ hcVar H lam h * hcVar H lam g := by
    rw [hDir_eq, hvar_h, hvar_g]
    exact hcInner_sq_le H hlam h g0
  have hDir_h_nn : 0 ≤ hcDirichlet H lam h := hcDirichlet_nonneg H hlam h
  have hDir_g_nn : 0 ≤ hcDirichlet H lam g := hcDirichlet_nonneg H hlam g
  have hprod :
      θ ^ 2 * (hcDirichlet H lam h) ^ 2 ≤ hcDirichlet H lam h * hcDirichlet H lam g := by
    calc
      θ ^ 2 * (hcDirichlet H lam h) ^ 2
          ≤ θ ^ 2 * (hcVar H lam h * hcVar H lam g) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg θ)
      _ = (θ * hcVar H lam h) * (θ * hcVar H lam g) := by ring
      _ ≤ hcDirichlet H lam h * hcDirichlet H lam g :=
            mul_le_mul (hgap h) (hgap g)
              (mul_nonneg hθ.le (hcVar_nonneg H hlam g)) hDir_h_nn
  by_cases h0 : hcDirichlet H lam h = 0
  · rw [h0]; positivity
  · have hpos : 0 < hcDirichlet H lam h := lt_of_le_of_ne hDir_h_nn (Ne.symm h0)
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hθ2]
    nlinarith

/-- **Step 2 (Local density-shift estimate, eq. (4.3))**: if `w` is a density (`ν(w) = 1`)
that does not depend on sites outside `T`, then
`|ν(w g) - ν(g)|^2 ≤ E(w) * ∑_{j ∈ T} E_j(h)`. -/
lemma hc_density_shift (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g w : Finset U → ℝ) (hw1 : hcE H lam w = 1)
    (T : Finset U)
    (hwT : ∀ j ∉ T, ∀ I ∈ (indepSets H).filter (fun I => j ∉ I ∧ hcUnblocked H I j),
      w (insert j I) = w I) :
    (hcE H lam (fun I => w I * g I) - hcE H lam g) ^ 2 ≤
      hcDirichlet H lam w * ∑ j ∈ T, hcSiteEnergy H lam j (hcPoisson H lam g) := by
  set h := hcPoisson H lam g
  have hshift :
      hcE H lam (fun I => w I * g I) - hcE H lam g = hcInner H lam w (hcLap H lam h) := by
    have h1 :
        hcE H lam (fun I => w I * g I) - hcE H lam g =
          hcE H lam (fun I => w I * (g I - hcE H lam g)) := by
      have hfun : (fun I => w I * (g I - hcE H lam g)) =
          (fun I => w I * g I - hcE H lam g * w I) := by ext I; ring
      rw [hfun, hcE_sub, hcE_smul, hw1, mul_one]
    rw [h1]
    unfold hcInner
    exact hcE_congr H lam fun I hI => by rw [hcLap_hcPoisson H hlam g hI]
  rw [hshift, hcInner_hcLap_eq_sum]
  have hsub :
      ∑ j : U, hcInner H lam w (hcLapV H lam j h) =
        ∑ j ∈ T, hcInner H lam w (hcLapV H lam j h) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT => ?_
    rw [hcInner_hcLapV H hlam]
    refine Finset.sum_eq_zero fun I hI => ?_
    rw [hwT j hjT I hI, sub_self, mul_zero, zero_mul]
  rw [hsub]
  have hsite_cs : ∀ j : U,
      |hcInner H lam w (hcLapV H lam j h)| ≤
        Real.sqrt (hcSiteEnergy H lam j w) * Real.sqrt (hcSiteEnergy H lam j h) := by
    intro j
    have hid : hcInner H lam w (hcLapV H lam j h) =
        hcInner H lam (hcLapV H lam j w) (hcLapV H lam j h) := by
      have h1 : hcInner H lam w (hcLapV H lam j h) =
          hcInner H lam w (hcLapV H lam j (hcLapV H lam j h)) := by
        unfold hcInner
        exact hcE_congr H lam fun I hI => by rw [hcLapV_idem H lam j h hI]
      rw [h1, hcInner_hcLapV_symm H hlam]
    have hsq : (hcInner H lam w (hcLapV H lam j h)) ^ 2 ≤
        hcSiteEnergy H lam j w * hcSiteEnergy H lam j h := by
      rw [hid, ← hcNormSq_hcLapV H hlam j w, ← hcNormSq_hcLapV H hlam j h]
      exact hcInner_sq_le H hlam _ _
    have hrhs_nn : 0 ≤ Real.sqrt (hcSiteEnergy H lam j w) * Real.sqrt (hcSiteEnergy H lam j h) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq' : |hcInner H lam w (hcLapV H lam j h)| ^ 2 ≤
        (Real.sqrt (hcSiteEnergy H lam j w) * Real.sqrt (hcSiteEnergy H lam j h)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (hcSiteEnergy_nonneg H hlam j w),
        Real.sq_sqrt (hcSiteEnergy_nonneg H hlam j h)]
      exact hsq
    nlinarith [abs_nonneg (hcInner H lam w (hcLapV H lam j h))]
  have habs :
      (∑ j ∈ T, hcInner H lam w (hcLapV H lam j h)) ^ 2 ≤
        (∑ j ∈ T, Real.sqrt (hcSiteEnergy H lam j w) * Real.sqrt (hcSiteEnergy H lam j h)) ^ 2 := by
    have h1 : |∑ j ∈ T, hcInner H lam w (hcLapV H lam j h)| ≤
        ∑ j ∈ T, Real.sqrt (hcSiteEnergy H lam j w) * Real.sqrt (hcSiteEnergy H lam j h) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hsite_cs j)
    have hnn : 0 ≤ ∑ j ∈ T, Real.sqrt (hcSiteEnergy H lam j w) * Real.sqrt (hcSiteEnergy H lam j h) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      (∑ j ∈ T, hcInner H lam w (hcLapV H lam j h)) ^ 2
          = |∑ j ∈ T, hcInner H lam w (hcLapV H lam j h)| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j ∈ T, Real.sqrt (hcSiteEnergy H lam j w) * Real.sqrt (hcSiteEnergy H lam j h)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun j => Real.sqrt (hcSiteEnergy H lam j w))
    (fun j => Real.sqrt (hcSiteEnergy H lam j h))
  have hs1 : ∑ j ∈ T, (Real.sqrt (hcSiteEnergy H lam j w)) ^ 2 =
      ∑ j ∈ T, hcSiteEnergy H lam j w :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hcSiteEnergy_nonneg H hlam j w)
  have hs2 : ∑ j ∈ T, (Real.sqrt (hcSiteEnergy H lam j h)) ^ 2 =
      ∑ j ∈ T, hcSiteEnergy H lam j h :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hcSiteEnergy_nonneg H hlam j h)
  rw [hs1, hs2] at hcs2
  have hEw : ∑ j ∈ T, hcSiteEnergy H lam j w ≤ hcDirichlet H lam w :=
    Finset.sum_le_univ_sum_of_nonneg fun j => hcSiteEnergy_nonneg H hlam j w
  have hEh_nn : 0 ≤ ∑ j ∈ T, hcSiteEnergy H lam j h :=
    Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg H hlam j h
  exact (habs.trans hcs2).trans (mul_le_mul_of_nonneg_right hEw hEh_nn)

end FiberGapAndPoisson

/-! ### Section 3: Capped Ghost-Color Lift Construction and Master Bijection -/

section LiftDefs

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Erasure probability `α_v(σ) = min(1, (a_v(σ) - 1) Λ_v)`. -/
noncomputable def alphaProb (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) (v : V) : ℝ :=
  min 1 (((availCard F L σ v : ℝ) - 1) * Λcap F Δ v)

/-- Capped hard-core activity `λ̃_v(σ) = min((a_v(σ) - 1)⁻¹, Λ_v)`. -/
noncomputable def lamTilde (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) (v : V) : ℝ :=
  min (1 / ((availCard F L σ v : ℝ) - 1)) (Λcap F Δ v)

/-- Capped birth probability `b̃_v(σ) = λ̃_v(σ) / (1 + λ̃_v(σ))`. -/
noncomputable def birthTilde (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) (v : V) : ℝ :=
  lamTilde F Δ L σ v / (1 + lamTilde F Δ L σ v)

/-- Sites colored `c` in `η`: `K_c(η) = {i | η i = c}`. -/
def Kc (c : C) (η : V → C) : Finset V :=
  Finset.univ.filter (fun i => η i = c)

/-- Eligible ghost sites `U_c(η) = {i | η i ≠ c ∧ c ∈ avail_i(η)}`.
Since `c ∈ avail_i(η)` already excludes all neighbors of `K_c(η)`, this equals
`{i ∉ N_F[K_c(η)] | c ∈ avail_i(η)}`. -/
def Uc (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (η : V → C) : Finset V :=
  Finset.univ.filter (fun i => η i ≠ c ∧ c ∈ avail F L η i)

/-- Embed a subset of `{v // v ∈ U}` into `Finset V`. -/
def liftSet {U : Finset V} (I : Finset {v // v ∈ U}) : Finset V :=
  I.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Pull back a subset `J : Finset V` into `Finset {v // v ∈ U}`. -/
def pullSet (U : Finset V) (J : Finset V) : Finset {v // v ∈ U} :=
  Finset.univ.filter (fun u => u.1 ∈ J)

/-- Restore color `c` on `S` over background coloring `η`: `π_η(S)`. -/
def restoreColor (c : C) (η : V → C) (S : Finset V) : V → C :=
  fun v => if v ∈ S then c else η v

/-- Fiber activity function on `Uc F L c η`. -/
noncomputable def fiberLam (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (η : V → C) (u : {v // v ∈ Uc F L c η}) : ℝ :=
  lamTilde F Δ L η u.1

/-- Product of `1 - α_i(η)` over `i ∈ K_c(η)`. -/
noncomputable def kcFactor (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (η : V → C) : ℝ :=
  ∏ i ∈ Kc c η, (1 - alphaProb F Δ L η i)

/-- Hard-core partition function `Z(η)` on `F[U_c(η)]`. -/
noncomputable def fiberZ (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (η : V → C) : ℝ :=
  hcZ (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)

/-- Unnormalized joint weight `|Ω| * μ̂_c(η, I)`. -/
noncomputable def jointWeight (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (η : V → C) (I : Finset {v // v ∈ Uc F L c η}) : ℝ :=
  kcFactor F Δ L c η * hcWeight (fiberLam F Δ L c η) I

/-- Unnormalized background marginal `|Ω| * ϖ_c(η) = kcFactor(η) * Z(η)`. -/
noncomputable def bgWeight (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (η : V → C) : ℝ :=
  kcFactor F Δ L c η * fiberZ F Δ L c η

/-- Fiber conditional mean `m_η = ν_η(g_η)`. -/
noncomputable def fiberMean (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (f : (V → C) → ℝ) (η : V → C) : ℝ :=
  hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
    (fun I => f (restoreColor c η (liftSet I)))

/-- Set of background colorings obtained by replacing `J ⊆ K_c(σ)` with colors in `A_i^{-c}(σ)`. -/
def replaceSet (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (σ : V → C) (J : Finset V) : Finset (V → C) :=
  Fintype.piFinset (fun i => if i ∈ J then (avail F L σ i).erase c else {σ i})

/-- Partial forward conditional weight on a subset `S ⊆ K_c(σ)` for erased set `J ⊆ S`. -/
noncomputable def fwdProbOn (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) (S J : Finset V) : ℝ :=
  (∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) * (∏ k ∈ J, lamTilde F Δ L σ k)

/-- Forward conditional probability of `(J, η)` given `σ`. -/
noncomputable def fwdProb (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (σ : V → C) (J : Finset V) : ℝ :=
  fwdProbOn F Δ L σ (Kc c σ) J

/-- Exact-mean capped ghost-color lift `f_c(σ) = E_{μ̂_c}[m_η | π_η(I) = σ]`. -/
noncomputable def liftFc (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (f : (V → C) → ℝ) (c : C) (σ : V → C) : ℝ :=
  ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
    fwdProb F Δ L c σ J * fiberMean F Δ L c f η

/-- Closed-neighborhood avoidance predicate `S ∩ N_F[i] = ∅`. -/
def avoidsClosedNbhd (F : SimpleGraph V) (i : V) (S : Finset V) : Prop :=
  i ∉ S ∧ ∀ u ∈ S, ¬ F.Adj i u

instance instDecidableAvoidsClosedNbhd (F : SimpleGraph V) [DecidableRel F.Adj]
    (i : V) (S : Finset V) : Decidable (avoidsClosedNbhd F i S) := by
  unfold avoidsClosedNbhd; infer_instance

end LiftDefs

section LiftProperties

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-! #### Availability, activity, and parameter inequalities -/

omit [DecidableEq V] in
lemma availCard_ge_quarter_Delta {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    (Δ : ℝ) / 4 ≤ (availCard F L σ v : ℝ) := by
  refine availCard_ge_s0 (by positivity) ?_ σ v
  intro u
  have hd : (F.degree u : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg u
  linarith [hL u]

omit [DecidableEq V] in
lemma availCard_ge_25 {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    (25 : ℝ) ≤ (availCard F L σ v : ℝ) := by
  have h1 := availCard_ge_quarter_Delta hdeg hL σ v
  have hΔr : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  linarith

omit [DecidableEq V] in
lemma availCard_sub_one_ge_24 {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    (24 : ℝ) ≤ (availCard F L σ v : ℝ) - 1 := by
  linarith [availCard_ge_25 hΔ hdeg hL σ v]

omit [DecidableEq V] in
lemma availCard_sub_one_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    0 < (availCard F L σ v : ℝ) - 1 := by
  linarith [availCard_sub_one_ge_24 hΔ hdeg hL σ v]

omit [DecidableEq V] in
lemma availCard_ge_2_nat {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    2 ≤ availCard F L σ v := by
  have h : (2 : ℝ) ≤ (availCard F L σ v : ℝ) := by linarith [availCard_ge_25 hΔ hdeg hL σ v]
  exact_mod_cast h

omit [DecidableEq V] in
lemma pInv_le_four_div_Delta {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    pInv F L σ v ≤ 4 / (Δ : ℝ) := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have h1 := pInv_le_inv_s0 (F := F) (L := L) (s₀ := (Δ : ℝ) / 4) (by positivity) (fun u => by
    have hd : (F.degree u : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg u
    linarith [hL u]) σ v
  have heq : 1 / ((Δ : ℝ) / 4) = 4 / (Δ : ℝ) := by field_simp [hΔpos.ne']
  linarith

lemma Λcap_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (v : V) :
    0 < Λcap F Δ v := by
  have h1 := (Λcap_bounds F Δ hΔ hdeg v).1
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hγ : 0 < γ₀ := gamma0_pos
  have hpos : 0 < γ₀ / (Δ : ℝ) := div_pos hγ hΔpos
  linarith

omit [DecidableEq V] in
lemma lamTilde_eq_alphaProb_div {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    lamTilde F Δ L σ v = alphaProb F Δ L σ v / ((availCard F L σ v : ℝ) - 1) := by
  have hpos := availCard_sub_one_pos hΔ hdeg hL σ v
  unfold lamTilde alphaProb
  by_cases h : 1 ≤ ((availCard F L σ v : ℝ) - 1) * Λcap F Δ v
  · have h' : 1 / ((availCard F L σ v : ℝ) - 1) ≤ Λcap F Δ v := by
      rw [div_le_iff₀ hpos]; linarith
    rw [min_eq_left h, min_eq_left h']
  · push Not at h
    have h' : Λcap F Δ v ≤ 1 / ((availCard F L σ v : ℝ) - 1) := by
      rw [le_div_iff₀ hpos]; linarith
    rw [min_eq_right h.le, min_eq_right h', mul_div_cancel_left₀ _ hpos.ne']

lemma alphaProb_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    0 < alphaProb F Δ L σ v := by
  unfold alphaProb
  exact lt_min one_pos (mul_pos (availCard_sub_one_pos hΔ hdeg hL σ v)
    (Λcap_pos (by omega) hdeg v))

omit [DecidableEq V] in
lemma alphaProb_le_one (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) (v : V) :
    alphaProb F Δ L σ v ≤ 1 :=
  min_le_left _ _

lemma lamTilde_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    0 < lamTilde F Δ L σ v := by
  rw [lamTilde_eq_alphaProb_div hΔ hdeg hL]
  exact div_pos (alphaProb_pos hΔ hdeg hL σ v) (availCard_sub_one_pos hΔ hdeg hL σ v)

omit [DecidableEq V] in
lemma lamTilde_le_Λcap (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (σ : V → C) (v : V) :
    lamTilde F Δ L σ v ≤ Λcap F Δ v :=
  min_le_right _ _

lemma alphaProb_eq_one_of_not_bad {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (L : V → Finset C) (σ : V → C) (v : V)
    (hgood : ¬ ((availCard F L σ v : ℝ) < τThresh F Δ v)) :
    alphaProb F Δ L σ v = 1 := by
  have hΛ : 0 < Λcap F Δ v := Λcap_pos hΔ hdeg v
  have hge : 1 + 1 / Λcap F Δ v ≤ (availCard F L σ v : ℝ) := by
    unfold τThresh at hgood; linarith
  have hmul : 1 ≤ ((availCard F L σ v : ℝ) - 1) * Λcap F Δ v := by
    have hsub : 1 / Λcap F Δ v ≤ (availCard F L σ v : ℝ) - 1 := by linarith
    have := mul_le_mul_of_nonneg_right hsub hΛ.le
    rwa [one_div_mul_cancel hΛ.ne'] at this
  unfold alphaProb
  exact min_eq_left hmul

lemma lamTilde_eq_Λcap_of_bad {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V)
    (hbad : (availCard F L σ v : ℝ) < τThresh F Δ v) :
    lamTilde F Δ L σ v = Λcap F Δ v := by
  have hΛ : 0 < Λcap F Δ v := Λcap_pos (by omega) hdeg v
  have ha : 0 < (availCard F L σ v : ℝ) - 1 := availCard_sub_one_pos hΔ hdeg hL σ v
  have hlt : (availCard F L σ v : ℝ) - 1 < 1 / Λcap F Δ v := by
    unfold τThresh at hbad; linarith
  have hle : Λcap F Δ v ≤ 1 / ((availCard F L σ v : ℝ) - 1) := by
    rw [le_div_iff₀ ha]
    have := mul_lt_mul_of_pos_right hlt hΛ
    rw [one_div_mul_cancel hΛ.ne'] at this
    linarith
  unfold lamTilde
  exact min_eq_right hle

lemma lamTilde_mul_one_sub_birthTilde_le_pInv {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 100 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (v : V) :
    lamTilde F Δ L σ v * (1 - birthTilde F Δ L σ v) ≤ pInv F L σ v := by
  have ha1 : 0 < (availCard F L σ v : ℝ) - 1 := availCard_sub_one_pos hΔ hdeg hL σ v
  have ha : 0 < (availCard F L σ v : ℝ) := by linarith
  have hα0 : 0 < alphaProb F Δ L σ v := alphaProb_pos hΔ hdeg hL σ v
  have hα1 : alphaProb F Δ L σ v ≤ 1 := alphaProb_le_one F Δ L σ v
  have hlam : lamTilde F Δ L σ v = alphaProb F Δ L σ v / ((availCard F L σ v : ℝ) - 1) :=
    lamTilde_eq_alphaProb_div hΔ hdeg hL σ v
  have h1lam : 0 < 1 + lamTilde F Δ L σ v := by linarith [lamTilde_pos hΔ hdeg hL σ v]
  have heq :
      lamTilde F Δ L σ v * (1 - birthTilde F Δ L σ v) =
        alphaProb F Δ L σ v / ((availCard F L σ v : ℝ) - 1 + alphaProb F Δ L σ v) := by
    unfold birthTilde
    rw [hlam]
    have hden : (availCard F L σ v : ℝ) - 1 + alphaProb F Δ L σ v ≠ 0 := by linarith
    field_simp [ha1.ne', hden]
    ring
  rw [heq]
  unfold pInv
  rw [div_le_div_iff₀ (by linarith) ha]
  nlinarith

lemma pInv_le_five_mul_pInv {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    {σ η : V → C} (hσ : σ ∈ Ω F L) (hη : η ∈ Ω F L) (i : V) :
    pInv F L η i ≤ 5 * pInv F L σ i := by
  have haσ_pos : (0 : ℝ) < (availCard F L σ i : ℝ) := Nat.cast_pos.mpr (availCard_pos hσ i)
  have haη_pos : (0 : ℝ) < (availCard F L η i : ℝ) := Nat.cast_pos.mpr (availCard_pos hη i)
  have haσ_le : (availCard F L σ i : ℝ) ≤ ((L i).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (avail_subset_list F L σ i)
  have hd : (F.degree i : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg i
  have hsub_nat : (L i).card - F.degree i ≤ availCard F L η i := availCard_ge_sub_degree F L η i
  have hdeg_le : F.degree i ≤ (L i).card := by
    have : (F.degree i : ℝ) ≤ ((L i).card : ℝ) := by linarith [hL i]
    exact_mod_cast this
  have haη_ge : ((L i).card : ℝ) - (Δ : ℝ) ≤ (availCard F L η i : ℝ) := by
    have hcast : (((L i).card - F.degree i : ℕ) : ℝ) = ((L i).card : ℝ) - (F.degree i : ℝ) :=
      Nat.cast_sub hdeg_le
    have hsub' : (((L i).card - F.degree i : ℕ) : ℝ) ≤ (availCard F L η i : ℝ) := by
      exact_mod_cast hsub_nat
    linarith
  have hfive : (availCard F L σ i : ℝ) ≤ 5 * (availCard F L η i : ℝ) := by
    linarith [hL i]
  unfold pInv
  rw [mul_one_div, div_le_div_iff₀ haη_pos haσ_pos]
  linarith

/-! #### Basic set and restoration properties -/

omit [DecidableEq V] in
lemma mem_Kc_iff (c : C) (η : V → C) (v : V) :
    v ∈ Kc c η ↔ η v = c := by
  simp [Kc]

omit [DecidableEq V] in
lemma mem_Uc_iff (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (η : V → C) (v : V) :
    v ∈ Uc F L c η ↔ η v ≠ c ∧ c ∈ avail F L η v := by
  simp [Uc]

omit [Fintype V] [DecidableEq V] in
lemma mem_liftSet_iff {U : Finset V} (I : Finset {v // v ∈ U}) (v : V) :
    v ∈ liftSet I ↔ ∃ hv : v ∈ U, ⟨v, hv⟩ ∈ I := by
  unfold liftSet
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨x, hx⟩, hmem, rfl⟩; exact ⟨hx, hmem⟩
  · rintro ⟨hv, hmem⟩; exact ⟨⟨v, hv⟩, hmem, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma liftSet_subset {U : Finset V} (I : Finset {v // v ∈ U}) :
    liftSet I ⊆ U := by
  intro v hv
  rcases (mem_liftSet_iff I v).mp hv with ⟨hU, _⟩
  exact hU

omit [Fintype V] in
lemma liftSet_pullSet {U J : Finset V} (hJU : J ⊆ U) :
    liftSet (pullSet U J) = J := by
  ext v
  rw [mem_liftSet_iff]
  unfold pullSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨hJU hv, hv⟩⟩

omit [Fintype V] in
lemma pullSet_liftSet {U : Finset V} (I : Finset {v // v ∈ U}) :
    pullSet U (liftSet I) = I := by
  ext u
  unfold pullSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_liftSet_iff]
  constructor
  · rintro ⟨_, hmem⟩; exact hmem
  · intro hmem; exact ⟨u.2, hmem⟩

omit [Fintype V] in
lemma liftSet_insert {U : Finset V} (x : {v // v ∈ U}) (I : Finset {v // v ∈ U}) :
    liftSet (insert x I) = insert x.1 (liftSet I) := by
  unfold liftSet
  simp

omit [Fintype V] in
lemma liftSet_erase {U : Finset V} (x : {v // v ∈ U}) (I : Finset {v // v ∈ U}) :
    liftSet (I.erase x) = (liftSet I).erase x.1 := by
  ext v
  simp only [mem_liftSet_iff, Finset.mem_erase]
  constructor
  · rintro ⟨hv, hne, hmem⟩
    exact ⟨fun h => hne (Subtype.ext h), hv, hmem⟩
  · rintro ⟨hne, hv, hmem⟩
    exact ⟨hv, fun h => hne (congrArg Subtype.val h), hmem⟩

omit [Fintype V] [DecidableEq C] in
lemma restoreColor_mem (c : C) (η : V → C) (S : Finset V) {v : V} (hv : v ∈ S) :
    restoreColor c η S v = c := by
  simp [restoreColor, hv]

omit [Fintype V] [DecidableEq C] in
lemma restoreColor_notMem (c : C) (η : V → C) (S : Finset V) {v : V} (hv : v ∉ S) :
    restoreColor c η S v = η v := by
  simp [restoreColor, hv]

omit [Fintype V] [DecidableEq C] in
lemma restoreColor_insert (c : C) (η : V → C) (S : Finset V) (x : V) :
    restoreColor c η (insert x S) = recolor (restoreColor c η S) x c := by
  ext v
  by_cases h : v = x
  · subst h; simp [restoreColor, recolor]
  · simp [restoreColor, recolor, h]

omit [Fintype V] [DecidableEq C] in
lemma restoreColor_erase (c : C) (η : V → C) (S : Finset V) (x : V) :
    restoreColor c η (S.erase x) = recolor (restoreColor c η S) x (η x) := by
  ext v
  by_cases h : v = x
  · subst h; simp [restoreColor, recolor]
  · simp [restoreColor, recolor, h]

lemma restoreColor_mem_Ω {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {η : V → C} (hη : η ∈ Ω F L)
    {I : Finset {v // v ∈ Uc F L c η}} (hI : I ∈ indepSets (F.induce (Uc F L c η : Set V))) :
    restoreColor c η (liftSet I) ∈ Ω F L := by
  rw [mem_Ω_iff] at hη ⊢
  rw [mem_indepSets_iff] at hI
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : v ∈ liftSet I
    · rw [restoreColor_mem c η _ hv]
      have hvU : v ∈ Uc F L c η := liftSet_subset I hv
      exact avail_subset_list F L η v ((mem_Uc_iff F L c η v).mp hvU).2
    · rw [restoreColor_notMem c η _ hv]
      exact hη.1 v
  · by_cases hu : u ∈ liftSet I <;> by_cases hv : v ∈ liftSet I
    · rcases (mem_liftSet_iff I u).mp hu with ⟨huU, huI⟩
      rcases (mem_liftSet_iff I v).mp hv with ⟨hvU, hvI⟩
      exact absurd huv (hI ⟨u, huU⟩ huI ⟨v, hvU⟩ hvI)
    · rw [restoreColor_mem c η _ hu, restoreColor_notMem c η _ hv]
      have huU : u ∈ Uc F L c η := liftSet_subset I hu
      have hcav := ((mem_Uc_iff F L c η u).mp huU).2
      rw [avail, Finset.mem_filter] at hcav
      exact (hcav.2 v huv).symm
    · rw [restoreColor_notMem c η _ hu, restoreColor_mem c η _ hv]
      have hvU : v ∈ Uc F L c η := liftSet_subset I hv
      have hcav := ((mem_Uc_iff F L c η v).mp hvU).2
      rw [avail, Finset.mem_filter] at hcav
      exact hcav.2 u huv.symm
    · rw [restoreColor_notMem c η _ hu, restoreColor_notMem c η _ hv]
      exact hη.2 u v huv

lemma Kc_restoreColor {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {η : V → C} {I : Finset {v // v ∈ Uc F L c η}} :
    Kc c (restoreColor c η (liftSet I)) = Kc c η ∪ liftSet I := by
  ext v
  simp only [mem_Kc_iff, Finset.mem_union]
  by_cases hv : v ∈ liftSet I
  · simp [restoreColor, hv]
  · simp [restoreColor, hv]

omit [DecidableEq V] in
lemma disjoint_Kc_liftSet {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {η : V → C} (I : Finset {v // v ∈ Uc F L c η}) :
    Disjoint (Kc c η) (liftSet I) := by
  rw [Finset.disjoint_left]
  intro v hvK hvI
  have hvU : v ∈ Uc F L c η := liftSet_subset I hvI
  exact ((mem_Uc_iff F L c η v).mp hvU).1 ((mem_Kc_iff c η v).mp hvK)

/-- Restoring color `c` on an independent set `I` in `U_c(η)` leaves `avail_i` unchanged
for every `i ∈ K_c(η) ∪ liftSet I`. -/
lemma avail_restoreColor_eq {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {η : V → C} {I : Finset {v // v ∈ Uc F L c η}}
    (hI : I ∈ indepSets (F.induce (Uc F L c η : Set V)))
    {i : V} (hi : i ∈ Kc c η ∪ liftSet I) :
    avail F L (restoreColor c η (liftSet I)) i = avail F L η i := by
  rw [mem_indepSets_iff] at hI
  ext b
  simp only [avail, Finset.mem_filter, and_congr_right_iff]
  intro _
  have hnb : ∀ u, F.Adj i u → u ∉ liftSet I := by
    intro u hiu huI
    rcases Finset.mem_union.mp hi with hiK | hiI
    · have huU : u ∈ Uc F L c η := liftSet_subset I huI
      have hcav := ((mem_Uc_iff F L c η u).mp huU).2
      rw [avail, Finset.mem_filter] at hcav
      exact hcav.2 i hiu.symm ((mem_Kc_iff c η i).mp hiK)
    · rcases (mem_liftSet_iff I i).mp hiI with ⟨hiU, hiI'⟩
      rcases (mem_liftSet_iff I u).mp huI with ⟨huU, huI'⟩
      exact hI ⟨i, hiU⟩ hiI' ⟨u, huU⟩ huI' hiu
  constructor <;> intro h u hiu
  · simpa [restoreColor, hnb u hiu] using h u hiu
  · simpa [restoreColor, hnb u hiu] using h u hiu

lemma availCard_restoreColor_eq {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {η : V → C} {I : Finset {v // v ∈ Uc F L c η}}
    (hI : I ∈ indepSets (F.induce (Uc F L c η : Set V)))
    {i : V} (hi : i ∈ Kc c η ∪ liftSet I) :
    availCard F L (restoreColor c η (liftSet I)) i = availCard F L η i := by
  unfold availCard; rw [avail_restoreColor_eq hI hi]

lemma mem_replaceSet_iff {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {σ : V → C} {J : Finset V} {η : V → C} :
    η ∈ replaceSet F L c σ J ↔
      (∀ i ∈ J, η i ∈ (avail F L σ i).erase c) ∧ (∀ i ∉ J, η i = σ i) := by
  unfold replaceSet
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i ∈ J
    · simpa [hi] using h1 i hi
    · simpa [hi] using h2 i hi

lemma replaceSet_mem_Ω {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {J : Finset V} (hJ : J ⊆ Kc c σ)
    {η : V → C} (hη : η ∈ replaceSet F L c σ J) :
    η ∈ Ω F L := by
  rw [mem_Ω_iff] at hσ ⊢
  rw [mem_replaceSet_iff] at hη
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · by_cases hv : v ∈ J
    · exact avail_subset_list F L σ v (Finset.mem_of_mem_erase (hη.1 v hv))
    · rw [hη.2 v hv]; exact hσ.1 v
  · by_cases hu : u ∈ J <;> by_cases hv : v ∈ J
    · have h1 := (mem_Kc_iff c σ u).mp (hJ hu)
      have h2 := (mem_Kc_iff c σ v).mp (hJ hv)
      exact absurd (h1.trans h2.symm) (hσ.2 u v huv)
    · rw [hη.2 v hv]
      have hav := Finset.mem_of_mem_erase (hη.1 u hu)
      rw [avail, Finset.mem_filter] at hav
      exact (hav.2 v huv).symm
    · rw [hη.2 u hu]
      have hav := Finset.mem_of_mem_erase (hη.1 v hv)
      rw [avail, Finset.mem_filter] at hav
      exact hav.2 u huv.symm
    · rw [hη.2 u hu, hη.2 v hv]
      exact hσ.2 u v huv

lemma Kc_of_mem_replaceSet {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {σ : V → C} {J : Finset V} {η : V → C} (hη : η ∈ replaceSet F L c σ J) :
    Kc c η = Kc c σ \ J := by
  rw [mem_replaceSet_iff] at hη
  ext i
  simp only [mem_Kc_iff, Finset.mem_sdiff]
  by_cases hi : i ∈ J
  · simp [hi, (Finset.mem_erase.mp (hη.1 i hi)).1]
  · simp [hi, hη.2 i hi]

lemma avail_of_mem_replaceSet {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {J : Finset V} (hJ : J ⊆ Kc c σ)
    {η : V → C} (hη : η ∈ replaceSet F L c σ J) {i : V} (hi : i ∈ Kc c σ) :
    avail F L η i = avail F L σ i := by
  rw [mem_Ω_iff] at hσ
  rw [mem_replaceSet_iff] at hη
  ext b
  simp only [avail, Finset.mem_filter, and_congr_right_iff]
  intro _
  have hnb : ∀ u, F.Adj i u → u ∉ J := by
    intro u hiu huJ
    have h1 := (mem_Kc_iff c σ i).mp hi
    have h2 := (mem_Kc_iff c σ u).mp (hJ huJ)
    exact hσ.2 i u hiu (h1.trans h2.symm)
  constructor <;> intro h u hiu
  · have := h u hiu; rwa [hη.2 u (hnb u hiu)] at this
  · rw [hη.2 u (hnb u hiu)]; exact h u hiu

lemma subset_Uc_of_mem_replaceSet {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {J : Finset V} (hJ : J ⊆ Kc c σ)
    {η : V → C} (hη : η ∈ replaceSet F L c σ J) :
    J ⊆ Uc F L c η := by
  intro i hi
  rw [mem_Uc_iff]
  refine ⟨(Finset.mem_erase.mp ((mem_replaceSet_iff.mp hη).1 i hi)).1, ?_⟩
  rw [avail_of_mem_replaceSet hσ hJ hη (hJ hi)]
  have hci : σ i = c := (mem_Kc_iff c σ i).mp (hJ hi)
  exact hci ▸ self_mem_avail hσ i

lemma pullSet_mem_indepSets_of_mem_replaceSet {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {J : Finset V} (hJ : J ⊆ Kc c σ)
    {η : V → C} :
    pullSet (Uc F L c η) J ∈ indepSets (F.induce (Uc F L c η : Set V)) := by
  rw [mem_indepSets_iff]
  rw [mem_Ω_iff] at hσ
  intro u hu v hv hadj
  unfold pullSet at hu hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have h1 := (mem_Kc_iff c σ u.1).mp (hJ hu)
  have h2 := (mem_Kc_iff c σ v.1).mp (hJ hv)
  exact hσ.2 u.1 v.1 hadj (h1.trans h2.symm)

lemma restoreColor_of_mem_replaceSet {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {σ : V → C} {J : Finset V} (hJ : J ⊆ Kc c σ)
    {η : V → C} (hη : η ∈ replaceSet F L c σ J) :
    restoreColor c η J = σ := by
  ext v
  by_cases hv : v ∈ J
  · rw [restoreColor_mem c η J hv]
    exact ((mem_Kc_iff c σ v).mp (hJ hv)).symm
  · rw [restoreColor_notMem c η J hv]
    exact (mem_replaceSet_iff.mp hη).2 v hv

lemma card_replaceSet {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {J : Finset V} (hJ : J ⊆ Kc c σ) :
    ((replaceSet F L c σ J).card : ℝ) = ∏ i ∈ J, ((availCard F L σ i : ℝ) - 1) := by
  unfold replaceSet
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have h1 :
      ∏ i : V, (((if i ∈ J then (avail F L σ i).erase c else ({σ i} : Finset C)).card : ℕ) : ℝ) =
        ∏ i ∈ J, ((((avail F L σ i).erase c).card : ℕ) : ℝ) := by
    have hsub := Finset.prod_subset (Finset.subset_univ J)
      (f := fun i : V =>
        (((if i ∈ J then (avail F L σ i).erase c else ({σ i} : Finset C)).card : ℕ) : ℝ))
      (fun i _ hiJ => by simp [hiJ])
    rw [← hsub]
    refine Finset.prod_congr rfl fun i hi => by simp [hi]
  rw [h1]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hci : σ i = c := (mem_Kc_iff c σ i).mp (hJ hi)
  have hmem : c ∈ avail F L σ i := hci ▸ self_mem_avail hσ i
  have hpos : 1 ≤ availCard F L σ i := availCard_pos hσ i
  rw [Finset.card_erase_of_mem hmem]
  change ((availCard F L σ i - 1 : ℕ) : ℝ) = (availCard F L σ i : ℝ) - 1
  rw [Nat.cast_sub hpos, Nat.cast_one]

/-- Exact total conditional probability mass 1 on any `S ⊆ K_c(σ)`. -/
lemma sum_fwdProbOn_eq_one {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {S : Finset V} (hS : S ⊆ Kc c σ) :
    ∑ J ∈ S.powerset, ∑ _η ∈ replaceSet F L c σ J, fwdProbOn F Δ L σ S J = 1 := by
  have hinner : ∀ J ∈ S.powerset,
      ∑ _η ∈ replaceSet F L c σ J, fwdProbOn F Δ L σ S J =
        (∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) * (∏ k ∈ J, alphaProb F Δ L σ k) := by
    intro J hJ
    have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
    rw [Finset.sum_const, nsmul_eq_mul, card_replaceSet hσ (hJS.trans hS)]
    unfold fwdProbOn
    calc
      (∏ i ∈ J, ((availCard F L σ i : ℝ) - 1)) *
          ((∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) * (∏ k ∈ J, lamTilde F Δ L σ k))
          = (∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) *
              ((∏ i ∈ J, ((availCard F L σ i : ℝ) - 1)) * (∏ k ∈ J, lamTilde F Δ L σ k)) := by
            ring
      _ = (∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) *
            (∏ k ∈ J, (((availCard F L σ k : ℝ) - 1) * lamTilde F Δ L σ k)) := by
            rw [Finset.prod_mul_distrib]
      _ = (∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) * (∏ k ∈ J, alphaProb F Δ L σ k) := by
            congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [lamTilde_eq_alphaProb_div hΔ hdeg hL σ k]
            exact mul_div_cancel₀ _ (availCard_sub_one_pos hΔ hdeg hL σ k).ne'
  rw [Finset.sum_congr rfl hinner]
  have hprod :
      ∏ k ∈ S, (alphaProb F Δ L σ k + (1 - alphaProb F Δ L σ k)) =
        ∑ J ∈ S.powerset,
          (∏ k ∈ J, alphaProb F Δ L σ k) * (∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) :=
    Finset.prod_add (fun k => alphaProb F Δ L σ k) (fun k => 1 - alphaProb F Δ L σ k) S
  have h1 : ∏ k ∈ S, (alphaProb F Δ L σ k + (1 - alphaProb F Δ L σ k)) = 1 := by
    calc
      ∏ k ∈ S, (alphaProb F Δ L σ k + (1 - alphaProb F Δ L σ k)) = ∏ _k ∈ S, (1 : ℝ) :=
        Finset.prod_congr rfl fun k _ => by ring
      _ = 1 := Finset.prod_const_one
  rw [hprod] at h1
  calc
    ∑ J ∈ S.powerset, (∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) * (∏ k ∈ J, alphaProb F Δ L σ k)
        = ∑ J ∈ S.powerset, (∏ k ∈ J, alphaProb F Δ L σ k) * (∏ k ∈ S \ J, (1 - alphaProb F Δ L σ k)) :=
          Finset.sum_congr rfl fun J _ => mul_comm _ _
    _ = 1 := h1

lemma sum_fwdProb_eq_one {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) :
    ∑ J ∈ (Kc c σ).powerset, ∑ _η ∈ replaceSet F L c σ J, fwdProb F Δ L c σ J = 1 :=
  sum_fwdProbOn_eq_one hΔ hdeg hL hσ (Finset.Subset.refl _)

lemma fwdProbOn_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (σ : V → C) (S J : Finset V) :
    0 ≤ fwdProbOn F Δ L σ S J := by
  unfold fwdProbOn
  refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) (Finset.prod_nonneg fun k _ => ?_)
  · linarith [alphaProb_le_one F Δ L σ k]
  · exact (lamTilde_pos hΔ hdeg hL σ k).le

omit [DecidableEq V] in
lemma kcFactor_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (η : V → C) :
    0 ≤ kcFactor F Δ L c η :=
  Finset.prod_nonneg fun k _ => by linarith [alphaProb_le_one F Δ L η k]

lemma fiberLam_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (c : C) (η : V → C) :
    ∀ u : {v // v ∈ Uc F L c η}, 0 < fiberLam F Δ L c η u :=
  fun u => lamTilde_pos hΔ hdeg hL η u.1

lemma fiberZ_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (c : C) (η : V → C) :
    0 < fiberZ F Δ L c η :=
  hcZ_pos _ (fiberLam_pos hΔ hdeg hL c η)

lemma bgWeight_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (c : C) (η : V → C) :
    0 ≤ bgWeight F Δ L c η :=
  mul_nonneg (kcFactor_nonneg F Δ L c η) (fiberZ_pos hΔ hdeg hL c η).le

lemma jointWeight_eq_bgWeight_mul_hcProb {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 100 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (c : C) (η : V → C)
    (I : Finset {v // v ∈ Uc F L c η}) :
    jointWeight F Δ L c η I =
      bgWeight F Δ L c η * hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I := by
  unfold jointWeight bgWeight hcProb fiberZ
  have hZ : hcZ (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) ≠ 0 :=
    (fiberZ_pos hΔ hdeg hL c η).ne'
  field_simp [hZ]

lemma jointWeight_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (c : C) (η : V → C)
    (I : Finset {v // v ∈ Uc F L c η}) :
    0 ≤ jointWeight F Δ L c η I := by
  rw [jointWeight_eq_bgWeight_mul_hcProb hΔ hdeg hL]
  exact mul_nonneg (bgWeight_nonneg hΔ hdeg hL c η)
    (hcProb_nonneg _ (fiberLam_pos hΔ hdeg hL c η) I)

omit [Fintype V] in
/-- Congruence of `hcZ` across equal vertex sets. -/
lemma hcZ_induce_congr (F : SimpleGraph V) [DecidableRel F.Adj] {U₁ U₂ : Finset V}
    (hU : U₁ = U₂) (lam : V → ℝ) :
    hcZ (F.induce (U₁ : Set V)) (fun u => lam u.1) =
      hcZ (F.induce (U₂ : Set V)) (fun u => lam u.1) := by
  subst hU; rfl

omit [Fintype V] in
/-- Congruence of `hcE` across equal vertex sets. -/
lemma hcE_induce_congr (F : SimpleGraph V) [DecidableRel F.Adj] {U₁ U₂ : Finset V}
    (hU : U₁ = U₂) (lam : V → ℝ) (g : Finset V → ℝ) :
    hcE (F.induce (U₁ : Set V)) (fun u => lam u.1) (fun I => g (liftSet I)) =
      hcE (F.induce (U₂ : Set V)) (fun u => lam u.1) (fun I => g (liftSet I)) := by
  subst hU; rfl

/-- **Master Disintegration / Reindexing Identity** for the capped ghost-color lift (eq. (4.1)):
summing over background-independent-set pairs `(η, I)` with joint weight `jointWeight` equals
summing over `(σ, J, η)` with forward weight `fwdProb`. -/
theorem sum_joint_eq_sum_fwd (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (L : V → Finset C) (c : C) (Φ : (V → C) → Finset V → (V → C) → ℝ) :
    ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
        jointWeight F Δ L c η I * Φ (restoreColor c η (liftSet I)) (liftSet I) η =
      ∑ σ ∈ Ω F L, ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
        fwdProb F Δ L c σ J * Φ σ J η := by
  let S₁ := (Ω F L).sigma (fun η => indepSets (F.induce (Uc F L c η : Set V)))
  let S₂ := ((Ω F L).sigma (fun σ => (Kc c σ).powerset)).sigma
    (fun p => replaceSet F L c p.1 p.2)
  have hbij :
      ∑ p ∈ S₁, jointWeight F Δ L c p.1 p.2 *
          Φ (restoreColor c p.1 (liftSet p.2)) (liftSet p.2) p.1 =
      ∑ q ∈ S₂, fwdProb F Δ L c q.1.1 q.1.2 * Φ q.1.1 q.1.2 q.2 := by
    refine Finset.sum_bij
      (fun p _ => ⟨⟨restoreColor c p.1 (liftSet p.2), liftSet p.2⟩, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨η, I⟩ hp
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      refine ⟨⟨restoreColor_mem_Ω hp.1 hp.2, ?_⟩, ?_⟩
      · rw [Kc_restoreColor]; exact Finset.subset_union_right
      · rw [mem_replaceSet_iff]
        refine ⟨fun i hi => ?_, fun i hi => (restoreColor_notMem c η (liftSet I) hi).symm⟩
        have hiU : i ∈ Uc F L c η := liftSet_subset I hi
        rw [Finset.mem_erase]
        refine ⟨((mem_Uc_iff F L c η i).mp hiU).1, ?_⟩
        rw [avail_restoreColor_eq hp.2 (Finset.mem_union_right _ hi)]
        exact self_mem_avail hp.1 i
    · rintro ⟨η₁, I₁⟩ _ ⟨η₂, I₂⟩ _ hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      rcases hEq with ⟨⟨_, hlift⟩, hη⟩
      subst hη
      have hI : I₁ = I₂ := by
        rw [← pullSet_liftSet I₁, ← pullSet_liftSet I₂, hlift]
      subst hI; rfl
    · rintro ⟨⟨σ, J⟩, η⟩ hq
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powerset] at hq ⊢
      rcases hq with ⟨⟨hσ, hJ⟩, hη⟩
      have hJU : J ⊆ Uc F L c η := subset_Uc_of_mem_replaceSet hσ hJ hη
      refine ⟨⟨η, pullSet (Uc F L c η) J⟩,
        ⟨replaceSet_mem_Ω hσ hJ hη, pullSet_mem_indepSets_of_mem_replaceSet hσ hJ⟩, ?_⟩
      simp only [liftSet_pullSet hJU, restoreColor_of_mem_replaceSet hJ hη]
    · rintro ⟨η, I⟩ hp
      simp only [S₁, Finset.mem_sigma] at hp
      congr 1
      unfold jointWeight fwdProb fwdProbOn kcFactor hcWeight
      have hKc : Kc c (restoreColor c η (liftSet I)) \ liftSet I = Kc c η := by
        rw [Kc_restoreColor]
        exact Finset.union_sdiff_cancel_right (disjoint_Kc_liftSet I)
      rw [hKc]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hav := availCard_restoreColor_eq hp.2 (Finset.mem_union_left _ hk)
        simp only [alphaProb, hav]
      · have hprod_map :
            ∏ k ∈ liftSet I, lamTilde F Δ L (restoreColor c η (liftSet I)) k =
              ∏ u ∈ I, lamTilde F Δ L (restoreColor c η (liftSet I)) u.1 := by
          unfold liftSet; rw [Finset.prod_map]; rfl
        rw [hprod_map]
        refine Finset.prod_congr rfl fun u hu => ?_
        have hav := availCard_restoreColor_eq hp.2
          (Finset.mem_union_right _ ((mem_liftSet_iff I u.1).mpr ⟨u.2, hu⟩))
        unfold fiberLam lamTilde
        rw [hav]
  have h1 :
      ∑ p ∈ S₁, jointWeight F Δ L c p.1 p.2 *
          Φ (restoreColor c p.1 (liftSet p.2)) (liftSet p.2) p.1 =
        ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          jointWeight F Δ L c η I * Φ (restoreColor c η (liftSet I)) (liftSet I) η := by
    dsimp only [S₁]; rw [Finset.sum_sigma']
  have h2 :
      ∑ q ∈ S₂, fwdProb F Δ L c q.1.1 q.1.2 * Φ q.1.1 q.1.2 q.2 =
        ∑ σ ∈ Ω F L, ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
          fwdProb F Δ L c σ J * Φ σ J η := by
    dsimp only [S₂]
    rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [← h1, ← h2]
  exact hbij

/-! #### Single-site factorization and coupling identities -/

/-- Factorization of `replaceSet` when removing a single site `i ∈ K_c(σ)`. -/
lemma sum_replaceSet_insert {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {σ : V → C} {i : V} (hi : i ∈ Kc c σ) {J' : Finset V} (hiJ : i ∉ J')
    (Φ : (V → C) → ℝ) :
    ∑ η ∈ replaceSet F L c σ (insert i J'), Φ η =
      ∑ b ∈ (avail F L σ i).erase c, ∑ η' ∈ replaceSet F L c σ J', Φ (recolor η' i b) := by
  let S := ((avail F L σ i).erase c) ×ˢ (replaceSet F L c σ J')
  have hbij :
      ∑ η ∈ replaceSet F L c σ (insert i J'), Φ η =
        ∑ p ∈ S, Φ (recolor p.2 i p.1) := by
    refine Finset.sum_bij (fun η _ => (η i, recolor η i c)) ?_ ?_ ?_ ?_
    · intro η hη
      rw [mem_replaceSet_iff] at hη
      simp only [S, Finset.mem_product, mem_replaceSet_iff]
      refine ⟨hη.1 i (Finset.mem_insert_self i J'), fun k hk => ?_, fun k hk => ?_⟩
      · have hki : k ≠ i := fun hEq => hiJ (hEq ▸ hk)
        simpa [recolor, hki] using hη.1 k (Finset.mem_insert_of_mem hk)
      · by_cases hki : k = i
        · subst hki; simpa [recolor] using ((mem_Kc_iff c σ k).mp hi).symm
        · have hk' : k ∉ insert i J' := by simp [hki, hk]
          simpa [recolor, hki] using hη.2 k hk'
    · intro η₁ _ η₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      ext v
      by_cases hv : v = i
      · subst hv; exact hEq.1
      · have := congrFun hEq.2 v
        simpa [recolor, hv] using this
    · rintro ⟨b, η'⟩ hp
      simp only [S, Finset.mem_product, mem_replaceSet_iff] at hp
      refine ⟨recolor η' i b, ?_, ?_⟩
      · rw [mem_replaceSet_iff]
        refine ⟨fun k hk => ?_, fun k hk => ?_⟩
        · rcases Finset.mem_insert.mp hk with rfl | hk'
          · simpa [recolor] using hp.1
          · have hki : k ≠ i := fun hEq => hiJ (hEq ▸ hk')
            simpa [recolor, hki] using hp.2.1 k hk'
        · have hki : k ≠ i := fun hEq => hk (hEq ▸ Finset.mem_insert_self i J')
          have hk' : k ∉ J' := fun h => hk (Finset.mem_insert_of_mem h)
          simpa [recolor, hki] using hp.2.2 k hk'
      · ext
        · simp [recolor]
        · rename_i v
          by_cases hv : v = i
          · subst hv
            have hη'i : η' v = σ v := hp.2.2 v hiJ
            change recolor (recolor η' v b) v c v = η' v
            rw [recolor_apply_self, hη'i, (mem_Kc_iff c σ v).mp hi]
          · simp [recolor, hv]
    · intro η _
      congr 1
      ext v
      by_cases hv : v = i <;> simp [recolor, hv]
  rw [hbij]
  exact Finset.sum_product' (s := (avail F L σ i).erase c) (t := replaceSet F L c σ J')
    (f := fun b η' => Φ (recolor η' i b))

/-- Single-site factorization of `fwdProbOn` when inserting `i`. -/
lemma fwdProbOn_insert {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (L : V → Finset C)
    (σ : V → C) {S J' : Finset V} {i : V} (hiJ : i ∉ J') :
    fwdProbOn F Δ L σ S (insert i J') =
      lamTilde F Δ L σ i * fwdProbOn F Δ L σ (S.erase i) J' := by
  unfold fwdProbOn
  have hsdiff : S \ insert i J' = S.erase i \ J' := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [hsdiff, Finset.prod_insert hiJ]
  ring

lemma fwdProbOn_notMem {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (L : V → Finset C)
    (σ : V → C) {S J' : Finset V} {i : V} (hi : i ∈ S) (hiJ : i ∉ J') :
    fwdProbOn F Δ L σ S J' =
      (1 - alphaProb F Δ L σ i) * fwdProbOn F Δ L σ (S.erase i) J' := by
  unfold fwdProbOn
  have hsdiff : S \ J' = insert i (S.erase i \ J') := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki; simp [hi, hiJ]
    · simp [hki]
  have hnot : i ∉ S.erase i \ J' := by simp
  rw [hsdiff, Finset.prod_insert hnot]
  ring

/-- Splitting a sum over `S.powerset` by membership of `i ∈ S`. -/
lemma sum_powerset_split {α : Type*} [DecidableEq α] (S : Finset α) {i : α} (hi : i ∈ S)
    (f : Finset α → ℝ) :
    ∑ J ∈ S.powerset, f J =
      ∑ J' ∈ (S.erase i).powerset, f J' + ∑ J' ∈ (S.erase i).powerset, f (insert i J') := by
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun J => i ∉ J)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  · refine Finset.sum_bij (fun J _ => J.erase i) ?_ ?_ ?_ ?_
    · intro J hJ
      rw [Finset.mem_filter, Finset.mem_powerset] at hJ
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase i hJ.1
    · intro J₁ hJ₁ J₂ hJ₂ hEq
      rw [Finset.mem_filter] at hJ₁ hJ₂
      have h1 : i ∈ J₁ := not_not.mp hJ₁.2
      have h2 : i ∈ J₂ := not_not.mp hJ₂.2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]
    · intro J' hJ'
      rw [Finset.mem_powerset] at hJ'
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (hJ' h)).1 rfl
      refine ⟨insert i J', ?_, Finset.erase_insert hiJ'⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hi (hJ'.trans (Finset.erase_subset i S)),
        not_not.mpr (Finset.mem_insert_self i J')⟩
    · intro J hJ
      have h1 : i ∈ J := not_not.mp (Finset.mem_filter.mp hJ).2
      rw [Finset.insert_erase h1]

/-- **Single-Site Recoloring Identity for `liftFc`**: recoloring a `c`-site `i` of `σ` to
`b ∈ A_i^{-c}(σ)` produces the exact same erasure distribution on the remaining `c`-sites
with site `i` set to `b`. -/
lemma liftFc_recolor {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} {f : (V → C) → ℝ} {c : C} {σ : V → C} (hσ : σ ∈ Ω F L)
    {i : V} (hi : σ i = c) {b : C} (hb : b ∈ (avail F L σ i).erase c) :
    liftFc F Δ L f c (recolor σ i b) =
      ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
        fwdProbOn F Δ L σ ((Kc c σ).erase i) J' * fiberMean F Δ L c f (recolor η' i b) := by
  have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
  have hKc : Kc c (recolor σ i b) = (Kc c σ).erase i := by
    ext k
    simp only [mem_Kc_iff, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki; simp [recolor, hbc]
    · simp [recolor, hki]
  have hnotAdj : ∀ k ∈ (Kc c σ).erase i, ¬ F.Adj i k := by
    intro k hk hadj
    rw [mem_Ω_iff] at hσ
    have hkσ : σ k = c := (mem_Kc_iff c σ k).mp (Finset.mem_of_mem_erase hk)
    exact hσ.2 i k hadj (hi.trans hkσ.symm)
  unfold liftFc fwdProb
  rw [hKc]
  refine Finset.sum_congr rfl fun J' hJ' => ?_
  have hJ'sub : J' ⊆ (Kc c σ).erase i := Finset.mem_powerset.mp hJ'
  have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (hJ'sub h)).1 rfl
  have hprob :
      fwdProbOn F Δ L (recolor σ i b) ((Kc c σ).erase i) J' =
        fwdProbOn F Δ L σ ((Kc c σ).erase i) J' := by
    unfold fwdProbOn
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hav := availCard_recolor_nonadj L (hnotAdj k (Finset.mem_sdiff.mp hk).1) σ b
      simp only [alphaProb, hav]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hav := availCard_recolor_nonadj L (hnotAdj k (hJ'sub hk)) σ b
      simp only [lamTilde, hav]
  rw [hprob]
  refine Finset.sum_bij (fun η _ => recolor η i c) ?_ ?_ ?_ ?_
  · intro η hη
    rw [mem_replaceSet_iff] at hη ⊢
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have hki : k ≠ i := fun hEq => hiJ' (hEq ▸ hk)
      have hav := avail_recolor_nonadj L (hnotAdj k (hJ'sub hk)) σ b
      have hkη := hη.1 k hk
      rw [hav] at hkη
      simpa [recolor, hki] using hkη
    · by_cases hki : k = i
      · subst hki; simp [recolor, hi]
      · have hkη := hη.2 k hk
        simpa [recolor, hki] using hkη
  · intro η₁ hη₁ η₂ hη₂ hEq
    rw [mem_replaceSet_iff] at hη₁ hη₂
    ext v
    by_cases hv : v = i
    · subst hv
      rw [hη₁.2 v hiJ', hη₂.2 v hiJ']
    · have := congrFun hEq v
      simpa [recolor, hv] using this
  · intro η' hη'
    rw [mem_replaceSet_iff] at hη'
    refine ⟨recolor η' i b, ?_, ?_⟩
    · rw [mem_replaceSet_iff]
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have hki : k ≠ i := fun hEq => hiJ' (hEq ▸ hk)
        have hav := avail_recolor_nonadj L (hnotAdj k (hJ'sub hk)) σ b
        rw [hav]
        simpa [recolor, hki] using hη'.1 k hk
      · by_cases hki : k = i
        · subst hki; simp [recolor]
        · simpa [recolor, hki] using hη'.2 k hk
    · ext v
      by_cases hv : v = i
      · subst hv; rw [hη'.2 v hiJ', hi]; simp [recolor]
      · simp [recolor, hv]
  · intro η hη
    rw [mem_replaceSet_iff] at hη
    congr 2
    ext v
    by_cases hv : v = i
    · subst hv; rw [hη.2 v hiJ']; simp [recolor]
    · simp [recolor, hv]

/-- **Exact Single-Site Mean Difference Identity**:
`f_c(σ) - E_i^{-c} f_c(σ)` factors through `1 - α_i(σ)`. -/
lemma liftFc_sub_EvMinusC {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ) {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {i : V} (hi : σ i = c) :
    liftFc F Δ L f c σ - EvMinusC F L i c (liftFc F Δ L f c) σ =
      (1 - alphaProb F Δ L σ i) *
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
          ∑ b ∈ (avail F L σ i).erase c,
            (fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
              (fiberMean F Δ L c f η' - fiberMean F Δ L c f (recolor η' i b)) := by
  have hiKc : i ∈ Kc c σ := (mem_Kc_iff c σ i).mpr hi
  have ha1 : (availCard F L σ i : ℝ) - 1 ≠ 0 := (availCard_sub_one_pos hΔ hdeg hL σ i).ne'
  have hmemc : c ∈ avail F L σ i := hi ▸ self_mem_avail hσ i
  have hcard_erase : (((avail F L σ i).erase c).card : ℝ) = (availCard F L σ i : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hmemc]
    have hpos : 1 ≤ availCard F L σ i := availCard_pos hσ i
    change ((availCard F L σ i - 1 : ℕ) : ℝ) = (availCard F L σ i : ℝ) - 1
    rw [Nat.cast_sub hpos, Nat.cast_one]
  set S' := (Kc c σ).erase i
  set M0 : ℝ :=
    ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
      fwdProbOn F Δ L σ S' J' * fiberMean F Δ L c f η'
  set M1 : ℝ :=
    (∑ b ∈ (avail F L σ i).erase c,
      ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
        fwdProbOn F Δ L σ S' J' * fiberMean F Δ L c f (recolor η' i b)) /
      ((availCard F L σ i : ℝ) - 1)
  have hEv : EvMinusC F L i c (liftFc F Δ L f c) σ = M1 := by
    unfold EvMinusC
    rw [if_pos hi]
    dsimp only [M1]
    refine congrArg (· / ((availCard F L σ i : ℝ) - 1)) ?_
    refine Finset.sum_congr rfl fun b hb => liftFc_recolor hσ hi hb
  have hfc : liftFc F Δ L f c σ = (1 - alphaProb F Δ L σ i) * M0 + alphaProb F Δ L σ i * M1 := by
    unfold liftFc fwdProb
    rw [sum_powerset_split (Kc c σ) hiKc]
    congr 1
    · dsimp only [M0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J' hJ' => ?_
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [fwdProbOn_notMem L σ hiKc hiJ']
      ring
    · have hterm2 :
          ∑ J' ∈ S'.powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
            fwdProbOn F Δ L σ (Kc c σ) (insert i J') * fiberMean F Δ L c f η =
          lamTilde F Δ L σ i *
            ∑ b ∈ (avail F L σ i).erase c,
              ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
                fwdProbOn F Δ L σ S' J' * fiberMean F Δ L c f (recolor η' i b) := by
        have h1 :
            ∑ J' ∈ S'.powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
              fwdProbOn F Δ L σ (Kc c σ) (insert i J') * fiberMean F Δ L c f η =
            ∑ J' ∈ S'.powerset, ∑ b ∈ (avail F L σ i).erase c, ∑ η' ∈ replaceSet F L c σ J',
              lamTilde F Δ L σ i *
                (fwdProbOn F Δ L σ S' J' * fiberMean F Δ L c f (recolor η' i b)) := by
          refine Finset.sum_congr rfl fun J' hJ' => ?_
          have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
          rw [sum_replaceSet_insert hiKc hiJ']
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun η' _ => ?_
          rw [fwdProbOn_insert L σ hiJ']
          ring
        rw [h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [Finset.mul_sum]
      rw [hterm2, lamTilde_eq_alphaProb_div hΔ hdeg hL σ i]
      dsimp only [M1]
      ring
  have hdiff : liftFc F Δ L f c σ - EvMinusC F L i c (liftFc F Δ L f c) σ =
      (1 - alphaProb F Δ L σ i) * (M0 - M1) := by
    rw [hfc, hEv]; ring
  rw [hdiff]
  congr 1
  have hM0 :
      M0 = ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
        ∑ _b ∈ (avail F L σ i).erase c,
          (fwdProbOn F Δ L σ S' J' / ((availCard F L σ i : ℝ) - 1)) * fiberMean F Δ L c f η' := by
    dsimp only [M0]
    refine Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun η' _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
    field_simp [ha1]
  have hM1 :
      M1 = ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
        ∑ b ∈ (avail F L σ i).erase c,
          (fwdProbOn F Δ L σ S' J' / ((availCard F L σ i : ℝ) - 1)) *
            fiberMean F Δ L c f (recolor η' i b) := by
    dsimp only [M1]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun J' _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun η' _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hM0, hM1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η' _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

/-! ### Section 4: Step 1 — Fiber Energy Compression, Displacement, and Good-Vertex Vanishing -/

/-- Unnormalized form of `⟨f, L_c f⟩`. -/
lemma card_mul_finInner_Lc_eq (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (f : (V → C) → ℝ) :
    finInner (Ω F L) f (Lc F L c f) =
      (∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, ∑ b ∈ (avail F L σ i).erase c,
        pInv F L σ i * (f σ - f (recolor σ i b)) ^ 2) / ((Ω F L).card : ℝ) := by
  unfold Lc
  rw [finInner_sum_right]
  have h1 :
      ∑ v : V, finInner (Ω F L) f (Qvc F L v c f) =
        ∑ v : V, finE (Ω F L) (fun σ =>
          if σ v = c then
            ∑ b ∈ (avail F L σ v).erase c, pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2
          else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [finInner_Qvc_eq_sum_diff]
    refine finE_congr (Ω F L) fun σ _ => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun b _ => by ring
    · rfl
  rw [h1, ← finE_sum]
  unfold finE
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [← Finset.sum_filter]
  rfl

/-- **Step 1a (Fiber energy compression, eq. (4.2))**:
`(1/|Ω|) ∑_η W_c(η) E_η(g_η) ≤ ⟨f, L_c f⟩`. -/
lemma step1_fiber_energy_compression {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 100 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (f : (V → C) → ℝ) (c : C) :
    ∑ η ∈ Ω F L, bgWeight F Δ L c η *
        hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
          (fun I => f (restoreColor c η (liftSet I))) ≤
      ∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, ∑ b ∈ (avail F L σ i).erase c,
        pInv F L σ i * (f σ - f (recolor σ i b)) ^ 2 := by
  have hrew :
      ∑ η ∈ Ω F L, bgWeight F Δ L c η *
          hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
            (fun I => f (restoreColor c η (liftSet I))) =
        ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          jointWeight F Δ L c η I *
            ∑ i ∈ liftSet I,
              (1 - birthTilde F Δ L η i) *
                (f (restoreColor c η (liftSet I)) -
                  f (recolor (restoreColor c η (liftSet I)) i (η i))) ^ 2 := by
    refine Finset.sum_congr rfl fun η _ => ?_
    calc
      bgWeight F Δ L c η *
          hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
            (fun I => f (restoreColor c η (liftSet I)))
          = ∑ u : {v // v ∈ Uc F L c η},
              bgWeight F Δ L c η *
                hcSiteEnergy (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) u
                  (fun I => f (restoreColor c η (liftSet I))) := by
            unfold hcDirichlet; exact Finset.mul_sum _ _ _
      _ = ∑ u : {v // v ∈ Uc F L c η},
            ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
              if u ∈ I then
                jointWeight F Δ L c η I * (1 - birthTilde F Δ L η u.1) *
                  (f (restoreColor c η (liftSet I)) -
                    f (recolor (restoreColor c η (liftSet I)) u.1 (η u.1))) ^ 2
              else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hcSiteEnergy_eq_death _ (fiberLam_pos hΔ hdeg hL c η) u, Finset.mul_sum,
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun I _ => ?_
            split_ifs with hu
            · rw [← mul_assoc, ← mul_assoc, ← jointWeight_eq_bgWeight_mul_hcProb hΔ hdeg hL,
                liftSet_erase, restoreColor_erase]
              rfl
            · simp
      _ = ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
            ∑ u : {v // v ∈ Uc F L c η},
              if u ∈ I then
                jointWeight F Δ L c η I * (1 - birthTilde F Δ L η u.1) *
                  (f (restoreColor c η (liftSet I)) -
                    f (recolor (restoreColor c η (liftSet I)) u.1 (η u.1))) ^ 2
              else 0 := Finset.sum_comm
      _ = ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
            jointWeight F Δ L c η I *
              ∑ i ∈ liftSet I,
                (1 - birthTilde F Δ L η i) *
                  (f (restoreColor c η (liftSet I)) -
                    f (recolor (restoreColor c η (liftSet I)) i (η i))) ^ 2 := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun u : {v // v ∈ Uc F L c η} => u ∈ I) = I := by
              ext u; simp
            rw [hfilt, Finset.mul_sum]
            unfold liftSet
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun u _ => by
              dsimp only [Function.Embedding.coeFn_mk]; ring
  rw [hrew]
  have hfwd := sum_joint_eq_sum_fwd F Δ L c (fun σ J η =>
    ∑ i ∈ J, (1 - birthTilde F Δ L η i) * (f σ - f (recolor σ i (η i))) ^ 2)
  rw [hfwd]
  refine Finset.sum_le_sum fun σ hσ => ?_
  have h1 :
      ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
          fwdProb F Δ L c σ J *
            ∑ i ∈ J, (1 - birthTilde F Δ L η i) * (f σ - f (recolor σ i (η i))) ^ 2 =
        ∑ i ∈ Kc c σ, ∑ J' ∈ ((Kc c σ).erase i).powerset,
          ∑ η ∈ replaceSet F L c σ (insert i J'),
            fwdProb F Δ L c σ (insert i J') *
              (1 - birthTilde F Δ L σ i) * (f σ - f (recolor σ i (η i))) ^ 2 := by
    have hcongr :
        ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
            fwdProb F Δ L c σ J *
              ∑ i ∈ J, (1 - birthTilde F Δ L η i) * (f σ - f (recolor σ i (η i))) ^ 2 =
          ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
            ∑ i ∈ Kc c σ,
              if i ∈ J then
                fwdProb F Δ L c σ J * (1 - birthTilde F Δ L σ i) *
                  (f σ - f (recolor σ i (η i))) ^ 2
              else 0 := by
      refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun η hη => ?_
      have hJsub : J ⊆ Kc c σ := Finset.mem_powerset.mp hJ
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Kc c σ).filter (fun i => i ∈ J) = J := by
        ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hJsub h, h⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hav : availCard F L η i = availCard F L σ i := by
        unfold availCard; rw [avail_of_mem_replaceSet hσ hJsub hη (hJsub hi)]
      have hbt : birthTilde F Δ L η i = birthTilde F Δ L σ i := by
        simp only [birthTilde, lamTilde, hav]
      rw [hbt]; ring
    rw [hcongr]
    simp_rw [Finset.sum_comm (s := replaceSet F L c σ _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [sum_powerset_split (Kc c σ) hi]
    have hzero :
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η ∈ replaceSet F L c σ J',
          (if i ∈ J' then
            fwdProb F Δ L c σ J' * (1 - birthTilde F Δ L σ i) *
              (f σ - f (recolor σ i (η i))) ^ 2
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun J' hJ' => Finset.sum_eq_zero fun η _ => ?_
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
      simp [hiJ']
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun η _ => by simp
  rw [h1]
  refine Finset.sum_le_sum fun i hi => ?_
  have h2 :
      ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
          fwdProb F Δ L c σ (insert i J') *
            (1 - birthTilde F Δ L σ i) * (f σ - f (recolor σ i (η i))) ^ 2 =
        ∑ b ∈ (avail F L σ i).erase c,
          lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) * (f σ - f (recolor σ i b)) ^ 2 := by
    have hfact :
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
            fwdProb F Δ L c σ (insert i J') *
              (1 - birthTilde F Δ L σ i) * (f σ - f (recolor σ i (η i))) ^ 2 =
          ∑ J' ∈ ((Kc c σ).erase i).powerset,
            ∑ b ∈ (avail F L σ i).erase c, ∑ _η' ∈ replaceSet F L c σ J',
              fwdProbOn F Δ L σ ((Kc c σ).erase i) J' *
                (lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) *
                  (f σ - f (recolor σ i b)) ^ 2) := by
      refine Finset.sum_congr rfl fun J' hJ' => ?_
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
      rw [sum_replaceSet_insert hi hiJ']
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun η' _ => ?_
      rw [recolor_apply_self]
      unfold fwdProb
      rw [fwdProbOn_insert L σ hiJ']
      ring
    rw [hfact, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hpull :
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ _η' ∈ replaceSet F L c σ J',
            fwdProbOn F Δ L σ ((Kc c σ).erase i) J' *
              (lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) *
                (f σ - f (recolor σ i b)) ^ 2) =
          (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ _η' ∈ replaceSet F L c σ J',
            fwdProbOn F Δ L σ ((Kc c σ).erase i) J') *
            (lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) *
              (f σ - f (recolor σ i b)) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J' _ => (Finset.sum_mul _ _ _).symm
    rw [hpull, sum_fwdProbOn_eq_one hΔ hdeg hL hσ (Finset.erase_subset i (Kc c σ)), one_mul]
  rw [h2]
  refine Finset.sum_le_sum fun b _ => ?_
  exact mul_le_mul_of_nonneg_right
    (lamTilde_mul_one_sub_birthTilde_le_pInv hΔ hdeg hL σ i) (sq_nonneg _)

/-- **Step 1b (Displacement bound, first part of eq. (eq:lift-disp))**:
`∑_c ‖f - f_c‖² ≤ (2 / θ) * ⟨f, L f⟩`. -/
lemma step1_displacement {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    {L : V → Finset C} (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - liftFc F Δ L f c σ) ≤
      (2 / thetaParam C_hc) * finInner (Ω F L) f (Lop F L f) := by
  have hθpos : 0 < thetaParam C_hc := thetaParam_pos C_hc
  have hper_c : ∀ c : C,
      finNormSq (Ω F L) (fun σ => f σ - liftFc F Δ L f c σ) ≤
        (1 / thetaParam C_hc) * finInner (Ω F L) f (Lc F L c f) := by
    intro c
    have hjensen :
        ∑ σ ∈ Ω F L, (f σ - liftFc F Δ L f c σ) ^ 2 ≤
          ∑ η ∈ Ω F L, bgWeight F Δ L c η *
            hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
              (fun I => f (restoreColor c η (liftSet I))) := by
      have hpt : ∀ σ ∈ Ω F L,
          (f σ - liftFc F Δ L f c σ) ^ 2 ≤
            ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
              fwdProb F Δ L c σ J * (f σ - fiberMean F Δ L c f η) ^ 2 := by
        intro σ hσ
        let S := (Kc c σ).powerset.sigma (fun J => replaceSet F L c σ J)
        have hsum1 : ∑ p ∈ S, fwdProb F Δ L c σ p.1 = 1 := by
          dsimp only [S]
          rw [Finset.sum_sigma]
          exact sum_fwdProb_eq_one hΔ hdeg hL hσ
        have hdiff : f σ - liftFc F Δ L f c σ =
            ∑ p ∈ S, fwdProb F Δ L c σ p.1 * (f σ - fiberMean F Δ L c f p.2) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
          unfold liftFc
          dsimp only [S]
          rw [Finset.sum_sigma]
        rw [hdiff]
        have hle := sq_sum_mul_le_sum_mul_sq S
          (w := fun p => fwdProb F Δ L c σ p.1)
          (x := fun p => f σ - fiberMean F Δ L c f p.2)
          (fun p _ => fwdProbOn_nonneg hΔ hdeg hL σ (Kc c σ) p.1) hsum1
        refine hle.trans_eq ?_
        dsimp only [S]
        rw [Finset.sum_sigma]
      calc
        ∑ σ ∈ Ω F L, (f σ - liftFc F Δ L f c σ) ^ 2
            ≤ ∑ σ ∈ Ω F L, ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                fwdProb F Δ L c σ J * (f σ - fiberMean F Δ L c f η) ^ 2 :=
              Finset.sum_le_sum hpt
        _ = ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
              jointWeight F Δ L c η I *
                (f (restoreColor c η (liftSet I)) - fiberMean F Δ L c f η) ^ 2 :=
              (sum_joint_eq_sum_fwd F Δ L c (fun σ _ η => (f σ - fiberMean F Δ L c f η) ^ 2)).symm
        _ = ∑ η ∈ Ω F L, bgWeight F Δ L c η *
              hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I))) := by
              refine Finset.sum_congr rfl fun η _ => ?_
              unfold hcVar fiberMean
              change ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                  jointWeight F Δ L c η I * _ =
                bgWeight F Δ L c η *
                  ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                    hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I * _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I _ => ?_
              rw [jointWeight_eq_bgWeight_mul_hcProb hΔ hdeg hL, mul_assoc]
    have hgap :
        ∑ η ∈ Ω F L, bgWeight F Δ L c η *
            hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
              (fun I => f (restoreColor c η (liftSet I))) ≤
          (1 / thetaParam C_hc) *
            ∑ η ∈ Ω F L, bgWeight F Δ L c η *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      have hlam : ∀ u : {v // v ∈ Uc F L c η},
          0 < fiberLam F Δ L c η u ∧ fiberLam F Δ L c η u ≤ Λcap F Δ u.1 :=
        fun u => ⟨fiberLam_pos hΔ hdeg hL c η u, lamTilde_le_Λcap F Δ L η u.1⟩
      have hg := fiber_hc_gap F Δ (by omega) hdeg hpad (Uc F L c η) (fiberLam F Δ L c η) hlam
        (fun I => f (restoreColor c η (liftSet I)))
      have hle :
          hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
              (fun I => f (restoreColor c η (liftSet I))) ≤
            (1 / thetaParam C_hc) *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I))) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hθpos]
        exact hg
      calc
        bgWeight F Δ L c η * hcVar _ _ _
            ≤ bgWeight F Δ L c η * ((1 / thetaParam C_hc) * hcDirichlet _ _ _) :=
              mul_le_mul_of_nonneg_left hle (bgWeight_nonneg hΔ hdeg hL c η)
        _ = (1 / thetaParam C_hc) * (bgWeight F Δ L c η * hcDirichlet _ _ _) := by ring
    have hcomp := step1_fiber_energy_compression hΔ hdeg hL f c
    have hcomb :
        ∑ σ ∈ Ω F L, (f σ - liftFc F Δ L f c σ) ^ 2 ≤
          (1 / thetaParam C_hc) *
            ∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, ∑ b ∈ (avail F L σ i).erase c,
              pInv F L σ i * (f σ - f (recolor σ i b)) ^ 2 :=
      hjensen.trans (hgap.trans (mul_le_mul_of_nonneg_left hcomp (by positivity)))
    rw [card_mul_finInner_Lc_eq]
    unfold finNormSq finInner finE
    have hsq : ∑ σ ∈ Ω F L, (f σ - liftFc F Δ L f c σ) * (f σ - liftFc F Δ L f c σ) =
        ∑ σ ∈ Ω F L, (f σ - liftFc F Δ L f c σ) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => (sq _).symm
    rw [hsq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcomb (Nat.cast_nonneg _)
  calc
    ∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - liftFc F Δ L f c σ)
        ≤ ∑ c ∈ colorUniv L, (1 / thetaParam C_hc) * finInner (Ω F L) f (Lc F L c f) :=
          Finset.sum_le_sum fun c _ => hper_c c
    _ = (1 / thetaParam C_hc) * ∑ c ∈ colorUniv L, finInner (Ω F L) f (Lc F L c f) :=
          (Finset.mul_sum _ _ _).symm
    _ = (1 / thetaParam C_hc) * (2 * finInner (Ω F L) f (Lop F L f)) := by
          congr 1
          rw [← finInner_sum_right,
            finInner_congr_right (Ω F L) (fun σ hσ => sum_Lc_eq_two_Lop F L f σ hσ),
            finInner_smul_right]
    _ = (2 / thetaParam C_hc) * finInner (Ω F L) f (Lop F L f) := by ring

/-- **Step 1c (Good-vertex vanishing, second part of eq. (eq:lift-disp))**:
`M_c^{good}(f_c, f_c) = 0` for every color `c`. -/
lemma step1_good_vanish {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < τThresh F Δ v)] (c : C) :
    McPred F L (fun σ v => ¬ ((availCard F L σ v : ℝ) < τThresh F Δ v)) c
      (liftFc F Δ L f c) (liftFc F Δ L f c) = 0 := by
  unfold McPred
  refine Finset.sum_eq_zero fun v _ => ?_
  unfold finE
  suffices h : ∑ σ ∈ Ω F L,
      (if σ v = c ∧ ¬ ((availCard F L σ v : ℝ) < τThresh F Δ v) then
        (1 - pInv F L σ v) *
          (liftFc F Δ L f c σ - EvMinusC F L v c (liftFc F Δ L f c) σ) *
          (liftFc F Δ L f c σ - EvMinusC F L v c (liftFc F Δ L f c) σ)
      else 0) = 0 by
    rw [h, zero_div]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  split_ifs with hcond
  · have hα : alphaProb F Δ L σ v = 1 :=
      alphaProb_eq_one_of_not_bad (by omega) hdeg L σ v hcond.2
    have hdiff := liftFc_sub_EvMinusC hΔ hdeg hL f hσ hcond.1
    rw [hα, sub_self, zero_mul] at hdiff
    rw [hdiff, mul_zero]
  · rfl

/-! ### Section 5: Step 3 — Bad-Vertex Mean Energy -/

/-- Effect of recoloring `i ∈ U_c(η)` to `c` on the eligible set `U_c`. -/
lemma Uc_recolor_c {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η) :
    Uc F L c (recolor η i c) = (Uc F L c η).filter (fun u => u ≠ i ∧ ¬ F.Adj i u) := by
  ext u
  simp only [mem_Uc_iff, Finset.mem_filter]
  by_cases hui : u = i
  · subst hui; simp [recolor]
  · by_cases hadj : F.Adj i u
    · have hnotav : c ∉ avail F L (recolor η i c) u := by
        rw [avail, Finset.mem_filter]
        intro h
        exact h.2 i hadj.symm (recolor_apply_self η i c)
      simp [hui, hadj, hnotav]
    · have hav := avail_recolor_nonadj L hadj η c
      rw [hav]
      simp [recolor, hui, hadj]

omit [DecidableEq V] in
/-- Relating `avoidsClosedNbhd` on `liftSet I` to unblockedness at `⟨i, hi⟩`. -/
lemma avoidsClosedNbhd_iff_unblocked {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η) (I : Finset {v // v ∈ Uc F L c η}) :
    avoidsClosedNbhd F i (liftSet I) ↔
      (⟨i, hi⟩ : {v // v ∈ Uc F L c η}) ∉ I ∧
        hcUnblocked (F.induce (Uc F L c η : Set V)) I ⟨i, hi⟩ := by
  unfold avoidsClosedNbhd hcUnblocked
  constructor
  · rintro ⟨hnot, hnb⟩
    refine ⟨fun hmem => hnot ((mem_liftSet_iff I i).mpr ⟨hi, hmem⟩), fun u hu hadj => ?_⟩
    exact hnb u.1 ((mem_liftSet_iff I u.1).mpr ⟨u.2, hu⟩) hadj
  · rintro ⟨hnot, hubl⟩
    refine ⟨fun hmem => ?_, fun u hu hadj => ?_⟩
    · rcases (mem_liftSet_iff I i).mp hmem with ⟨_, hmem'⟩
      exact hnot hmem'
    · rcases (mem_liftSet_iff I u).mp hu with ⟨huU, huI⟩
      exact hubl ⟨u, huU⟩ huI hadj

/-- Exact conditional-measure formula for `m_{η^{i ← c}}` in terms of `B_i(η)`. -/
lemma fiberMean_recolor_c {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ) {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η) :
    let H := F.induce (Uc F L c η : Set V)
    let lam := fiberLam F Δ L c η
    let iv : {v // v ∈ Uc F L c η} := ⟨i, hi⟩
    let Bi := (indepSets H).filter (fun I => iv ∉ I ∧ hcUnblocked H I iv)
    let νBi := ∑ I ∈ Bi, hcProb H lam I
    0 < νBi ∧
    fiberMean F Δ L c f (recolor η i c) =
      (∑ I ∈ Bi, hcProb H lam I * f (restoreColor c η (liftSet (insert iv I)))) / νBi := by
  intro H lam iv Bi νBi
  have hlamPos : ∀ u, 0 < lam u := fiberLam_pos hΔ hdeg hL c η
  have hZpos : 0 < hcZ H lam := hcZ_pos H hlamPos
  have hEmpty : (∅ : Finset {v // v ∈ Uc F L c η}) ∈ Bi := by
    simp [Bi, empty_mem_indepSets, hcUnblocked]
  have hνpos : 0 < νBi := by
    have hsingle : hcProb H lam ∅ ≤ νBi :=
      Finset.single_le_sum (f := hcProb H lam) (fun I _ => hcProb_nonneg H hlamPos I) hEmpty
    linarith [hcProb_pos H hlamPos ∅]
  refine ⟨hνpos, ?_⟩
  let η0 := recolor η i c
  have hUc0 : Uc F L c η0 = (Uc F L c η).filter (fun u => u ≠ i ∧ ¬ F.Adj i u) :=
    Uc_recolor_c hi
  have hUc0_sub : Uc F L c η0 ⊆ Uc F L c η := by
    rw [hUc0]; exact Finset.filter_subset _ _
  have hlam0_eq : ∀ u : {v // v ∈ Uc F L c η0},
      fiberLam F Δ L c η0 u = lamTilde F Δ L η u.1 := by
    intro u
    have hu : u.1 ∈ (Uc F L c η).filter (fun w => w ≠ i ∧ ¬ F.Adj i w) := hUc0 ▸ u.2
    rw [Finset.mem_filter] at hu
    have hav := availCard_recolor_nonadj L hu.2.2 η c
    unfold fiberLam lamTilde
    rw [hav]
  have hsum_bij_gen : ∀ Φ : Finset V → ℝ,
      ∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
          hcWeight (fiberLam F Δ L c η0) I0 * Φ (liftSet I0) =
        ∑ I ∈ Bi, hcWeight lam I * Φ (liftSet I) := by
    intro Φ
    refine Finset.sum_bij (fun I0 _ => pullSet (Uc F L c η) (liftSet I0)) ?_ ?_ ?_ ?_
    · intro I0 hI0
      have hsub : liftSet I0 ⊆ Uc F L c η := (liftSet_subset I0).trans hUc0_sub
      have hlift : liftSet (pullSet (Uc F L c η) (liftSet I0)) = liftSet I0 := liftSet_pullSet hsub
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_indepSets_iff] at hI0 ⊢
        intro u hu v hv hadj
        have hu' : u.1 ∈ liftSet I0 := (Finset.mem_filter.mp hu).2
        have hv' : v.1 ∈ liftSet I0 := (Finset.mem_filter.mp hv).2
        rcases (mem_liftSet_iff I0 u.1).mp hu' with ⟨hu0, huI0⟩
        rcases (mem_liftSet_iff I0 v.1).mp hv' with ⟨hv0, hvI0⟩
        exact hI0 ⟨u.1, hu0⟩ huI0 ⟨v.1, hv0⟩ hvI0 hadj
      · rw [← avoidsClosedNbhd_iff_unblocked hi, hlift]
        unfold avoidsClosedNbhd
        refine ⟨fun hmem => ?_, fun u hu hadj => ?_⟩
        · have hu0 := liftSet_subset I0 hmem
          rw [hUc0, Finset.mem_filter] at hu0
          exact hu0.2.1 rfl
        · have hu0 := liftSet_subset I0 hu
          rw [hUc0, Finset.mem_filter] at hu0
          exact hu0.2.2 hadj
    · intro I₁ _ I₂ _ hEq
      have h1 := congrArg liftSet hEq
      rw [liftSet_pullSet ((liftSet_subset I₁).trans hUc0_sub),
        liftSet_pullSet ((liftSet_subset I₂).trans hUc0_sub)] at h1
      rw [← pullSet_liftSet I₁, ← pullSet_liftSet I₂, h1]
    · intro I hI
      rw [Finset.mem_filter] at hI
      have havoid := (avoidsClosedNbhd_iff_unblocked hi I).mpr hI.2
      have hsub0 : liftSet I ⊆ Uc F L c η0 := by
        intro u hu
        rw [hUc0, Finset.mem_filter]
        refine ⟨liftSet_subset I hu, ?_, havoid.2 u hu⟩
        intro hEq; subst hEq; exact havoid.1 hu
      refine ⟨pullSet (Uc F L c η0) (liftSet I), ?_, ?_⟩
      · rw [mem_indepSets_iff]
        intro u hu v hv hadj
        have hu' : u.1 ∈ liftSet I := (Finset.mem_filter.mp hu).2
        have hv' : v.1 ∈ liftSet I := (Finset.mem_filter.mp hv).2
        rcases (mem_liftSet_iff I u.1).mp hu' with ⟨huU, huI⟩
        rcases (mem_liftSet_iff I v.1).mp hv' with ⟨hvU, hvI⟩
        exact (mem_indepSets_iff H I).mp hI.1 ⟨u.1, huU⟩ huI ⟨v.1, hvU⟩ hvI hadj
      · rw [liftSet_pullSet hsub0, pullSet_liftSet]
    · intro I0 _
      have hsub : liftSet I0 ⊆ Uc F L c η := (liftSet_subset I0).trans hUc0_sub
      have hlift : liftSet (pullSet (Uc F L c η) (liftSet I0)) = liftSet I0 := liftSet_pullSet hsub
      rw [hlift]
      congr 1
      have hw1 : hcWeight (fiberLam F Δ L c η0) I0 = ∏ v ∈ liftSet I0, lamTilde F Δ L η v := by
        unfold hcWeight liftSet
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun u _ => hlam0_eq u
      have hw2 : hcWeight lam (pullSet (Uc F L c η) (liftSet I0)) =
          ∏ v ∈ liftSet I0, lamTilde F Δ L η v := by
        have h1 : ∏ v ∈ liftSet (pullSet (Uc F L c η) (liftSet I0)), lamTilde F Δ L η v =
            hcWeight lam (pullSet (Uc F L c η) (liftSet I0)) := by
          unfold liftSet hcWeight; rw [Finset.prod_map]; rfl
        rw [← h1, hlift]
      rw [hw1, hw2]
  have hZ0 : hcZ (F.induce (Uc F L c η0 : Set V)) (fiberLam F Δ L c η0) = hcZ H lam * νBi := by
    have h1 := hsum_bij_gen (fun _ => 1)
    simp only [mul_one] at h1
    change (∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
      hcWeight (fiberLam F Δ L c η0) I0) = hcZ H lam * νBi
    rw [h1]
    dsimp only [νBi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold hcProb
    rw [mul_div_cancel₀ _ hZpos.ne']
  have hnum :
      ∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
          hcWeight (fiberLam F Δ L c η0) I0 * f (restoreColor c η0 (liftSet I0)) =
        hcZ H lam * ∑ I ∈ Bi, hcProb H lam I * f (restoreColor c η (liftSet (insert iv I))) := by
    have h1 := hsum_bij_gen (fun S => f (restoreColor c η0 S))
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hrest : restoreColor c η0 (liftSet I) = restoreColor c η (liftSet (insert iv I)) := by
      rw [liftSet_insert, restoreColor_insert]
      ext v
      by_cases hv : v = i
      · subst hv; simp [restoreColor, recolor, η0, iv]
      · by_cases hmem : v ∈ liftSet I <;> simp [restoreColor, recolor, η0, iv, hv, hmem]
    rw [hrest]
    unfold hcProb
    field_simp [hZpos.ne']
  unfold fiberMean hcE
  have hprob_sum :
      ∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
          hcProb (F.induce (Uc F L c η0 : Set V)) (fiberLam F Δ L c η0) I0 *
            f (restoreColor c η0 (liftSet I0)) =
        (∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
          hcWeight (fiberLam F Δ L c η0) I0 * f (restoreColor c η0 (liftSet I0))) /
          hcZ (F.induce (Uc F L c η0 : Set V)) (fiberLam F Δ L c η0) := by
    unfold hcProb
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  rw [hprob_sum, hnum, hZ0]
  field_simp [hZpos.ne', hνpos.ne']

/-- Pointwise fiber estimate for Step 3 at a bad site `i ∈ U_c(η) ∩ B(η)`. -/
lemma step3_fiber_pointwise {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ) {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η)
    (hbad : (availCard F L η i : ℝ) < τThresh F Δ i) :
    let H := F.induce (Uc F L c η : Set V)
    let lam := fiberLam F Δ L c η
    let iv : {v // v ∈ Uc F L c η} := ⟨i, hi⟩
    let g : Finset {v // v ∈ Uc F L c η} → ℝ := fun I => f (restoreColor c η (liftSet I))
    let Bi := (indepSets H).filter (fun I => iv ∉ I ∧ hcUnblocked H I iv)
    let νBi := ∑ I ∈ Bi, hcProb H lam I
    let Ti := Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j)
    (νBi / ((availCard F L η i : ℝ) - 1)) *
        (fiberMean F Δ L c f (recolor η i c) - fiberMean F Δ L c f η) ^ 2 ≤
      4 * hcSiteEnergy H lam iv g +
        (12 / ((availCard F L η i : ℝ) - 1)) *
          ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g) := by
  intro H lam iv g Bi νBi Ti
  have hlamPos : ∀ u, 0 < lam u := fiberLam_pos hΔ hdeg hL c η
  have ⟨hνpos, hm0⟩ := fiberMean_recolor_c hΔ hdeg hL f hi
  have ha1_pos : 0 < (availCard F L η i : ℝ) - 1 := availCard_sub_one_pos hΔ hdeg hL η i
  set m0 := fiberMean F Δ L c f (recolor η i c)
  set m := hcE H lam g
  set m_cond := (∑ I ∈ Bi, hcProb H lam I * g I) / νBi
  have hsplit_sq : (m0 - m) ^ 2 ≤ 2 * (m0 - m_cond) ^ 2 + 2 * (m_cond - m) ^ 2 := by
    nlinarith [sq_nonneg ((m0 - m_cond) - (m_cond - m))]
  have hterm1 :
      (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m0 - m_cond) ^ 2) ≤
        4 * hcSiteEnergy H lam iv g := by
    have hdiff : m0 - m_cond =
        ∑ I ∈ Bi, (hcProb H lam I / νBi) * (g (insert iv I) - g I) := by
      rw [hm0]
      dsimp only [m_cond, g]
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun I _ => by ring
    have hw_nn : ∀ I ∈ Bi, 0 ≤ hcProb H lam I / νBi :=
      fun I _ => div_nonneg (hcProb_nonneg H hlamPos I) hνpos.le
    have hw_sum : ∑ I ∈ Bi, hcProb H lam I / νBi = 1 := by
      rw [← Finset.sum_div, div_self hνpos.ne']
    have hjens := sq_sum_mul_le_sum_mul_sq Bi hw_nn hw_sum (x := fun I => g (insert iv I) - g I)
    rw [← hdiff] at hjens
    have hmulν :
        νBi * (m0 - m_cond) ^ 2 ≤
          (1 / hcBirthProb lam iv) * hcSiteEnergy H lam iv g := by
      have h1 := mul_le_mul_of_nonneg_left hjens hνpos.le
      rw [Finset.mul_sum] at h1
      have h2 :
          ∑ I ∈ Bi, νBi * (hcProb H lam I / νBi * (g (insert iv I) - g I) ^ 2) =
            (1 / hcBirthProb lam iv) * hcSiteEnergy H lam iv g := by
        unfold hcSiteEnergy
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        have hνne : νBi ≠ 0 := hνpos.ne'
        have hbpos : hcBirthProb lam iv ≠ 0 := (hcBirthProb_pos hlamPos iv).ne'
        field_simp [hνne, hbpos]
      linarith
    have hlam_iv : lam iv = Λcap F Δ i := lamTilde_eq_Λcap_of_bad hΔ hdeg hL η i hbad
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
    have hΔ100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hΛlo : γ₀ / (Δ : ℝ) ≤ lam iv := by
      rw [hlam_iv]; exact (Λcap_bounds F Δ (by omega) hdeg i).1
    have hconst : 2 / (((availCard F L η i : ℝ) - 1) * hcBirthProb lam iv) ≤ 4 := by
      have hb_pos : 0 < hcBirthProb lam iv := hcBirthProb_pos hlamPos iv
      have hinv_b : 1 / hcBirthProb lam iv ≤ 1 + (Δ : ℝ) / γ₀ := by
        unfold hcBirthProb
        have hlam_pos : 0 < lam iv := hlamPos iv
        have h1 : 1 / (lam iv / (1 + lam iv)) = 1 + 1 / lam iv := by
          field_simp [hlam_pos.ne']
          ring
        rw [h1]
        have h2 : 1 / lam iv ≤ (Δ : ℝ) / γ₀ := by
          rw [div_le_div_iff₀ hlam_pos gamma0_pos]
          have := mul_le_mul_of_nonneg_right hΛlo hΔpos.le
          rw [div_mul_cancel₀ _ hΔpos.ne'] at this
          linarith
        linarith
      have ha_lo : (Δ : ℝ) / 4 - 1 ≤ (availCard F L η i : ℝ) - 1 := by
        linarith [availCard_ge_quarter_Delta hdeg hL η i]
      have hstep : 2 * (1 / hcBirthProb lam iv) ≤ 4 * ((availCard F L η i : ℝ) - 1) := by
        have hγ : γ₀ = 679 / 250 := rfl
        rw [hγ] at hinv_b
        linarith
      rw [div_le_iff₀ (mul_pos ha1_pos hb_pos)]
      have h3 := mul_le_mul_of_nonneg_right hstep hb_pos.le
      rw [mul_assoc, one_div_mul_cancel hb_pos.ne', mul_one] at h3
      linarith
    calc
      (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m0 - m_cond) ^ 2)
          = (2 / ((availCard F L η i : ℝ) - 1)) * (νBi * (m0 - m_cond) ^ 2) := by ring
      _ ≤ (2 / ((availCard F L η i : ℝ) - 1)) *
            ((1 / hcBirthProb lam iv) * hcSiteEnergy H lam iv g) :=
          mul_le_mul_of_nonneg_left hmulν (by positivity)
      _ = (2 / (((availCard F L η i : ℝ) - 1) * hcBirthProb lam iv)) *
            hcSiteEnergy H lam iv g := by
          have hbpos : hcBirthProb lam iv ≠ 0 := (hcBirthProb_pos hlamPos iv).ne'
          field_simp [ha1_pos.ne', hbpos]
      _ ≤ 4 * hcSiteEnergy H lam iv g :=
          mul_le_mul_of_nonneg_right hconst (hcSiteEnergy_nonneg H hlamPos iv g)
  have hterm2 :
      (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m_cond - m) ^ 2) ≤
        (12 / ((availCard F L η i : ℝ) - 1)) *
          ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g) := by
    let w : Finset {v // v ∈ Uc F L c η} → ℝ := fun I => if I ∈ Bi then 1 / νBi else 0
    have hw1 : hcE H lam w = 1 := by
      unfold hcE
      have hcongr :
          ∑ I ∈ indepSets H, hcProb H lam I * w I = ∑ I ∈ Bi, hcProb H lam I * (1 / νBi) := by
        have hfilt : (indepSets H).filter (fun I => I ∈ Bi) = Bi := by
          ext I; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        calc
          ∑ I ∈ indepSets H, hcProb H lam I * w I
              = ∑ I ∈ indepSets H, if I ∈ Bi then hcProb H lam I * (1 / νBi) else 0 := by
                refine Finset.sum_congr rfl fun I _ => by dsimp only [w]; split_ifs <;> ring
          _ = ∑ I ∈ (indepSets H).filter (fun I => I ∈ Bi), hcProb H lam I * (1 / νBi) :=
                (Finset.sum_filter _ _).symm
          _ = ∑ I ∈ Bi, hcProb H lam I * (1 / νBi) := by rw [hfilt]
      rw [hcongr, ← Finset.sum_mul, mul_one_div, div_self hνpos.ne']
    have hwg : hcE H lam (fun I => w I * g I) = m_cond := by
      unfold hcE
      have hcongr :
          ∑ I ∈ indepSets H, hcProb H lam I * (w I * g I) =
            ∑ I ∈ Bi, hcProb H lam I * g I / νBi := by
        calc
          ∑ I ∈ indepSets H, hcProb H lam I * (w I * g I)
              = ∑ I ∈ indepSets H, if I ∈ Bi then hcProb H lam I * g I / νBi else 0 := by
                refine Finset.sum_congr rfl fun I _ => by dsimp only [w]; split_ifs <;> ring
          _ = ∑ I ∈ (indepSets H).filter (fun I => I ∈ Bi), hcProb H lam I * g I / νBi :=
                (Finset.sum_filter _ _).symm
          _ = ∑ I ∈ Bi, hcProb H lam I * g I / νBi := by
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext I; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      rw [hcongr, ← Finset.sum_div]
    have hwT : ∀ j ∉ Ti, ∀ I ∈ (indepSets H).filter (fun I => j ∉ I ∧ hcUnblocked H I j),
        w (insert j I) = w I := by
      intro j hj I hI
      rw [Finset.mem_filter] at hj hI
      push Not at hj
      have hjne : j ≠ iv := (hj (Finset.mem_univ j)).1
      have hjnadj : ¬ H.Adj iv j := (hj (Finset.mem_univ j)).2
      have hins_ind : insert j I ∈ indepSets H := indepSets_insert hI.1 hI.2.2
      have hiff : insert j I ∈ Bi ↔ I ∈ Bi := by
        simp only [Bi, Finset.mem_filter, hI.1, hins_ind, true_and, Finset.mem_insert,
          hcUnblocked_insert_of_not_adj hjnadj, hjne.symm, false_or]
      dsimp only [w]
      by_cases hmem : I ∈ Bi
      · rw [if_pos (hiff.mpr hmem), if_pos hmem]
      · rw [if_neg (fun h => hmem (hiff.mp h)), if_neg hmem]
    have hshift := hc_density_shift H hlamPos g w hw1 Ti hwT
    rw [hwg] at hshift
    have hEw : νBi * hcDirichlet H lam w ≤ 6 := by
      have hzero : ∀ j ∉ Ti, hcSiteEnergy H lam j w = 0 := by
        intro j hj
        unfold hcSiteEnergy
        refine Finset.sum_eq_zero fun I hI => ?_
        rw [hwT j hj I hI, sub_self, zero_pow two_ne_zero, mul_zero]
      have hDir_eq : hcDirichlet H lam w = ∑ j ∈ Ti, hcSiteEnergy H lam j w := by
        unfold hcDirichlet
        symm
        exact Finset.sum_subset (Finset.subset_univ Ti) fun j _ hj => hzero j hj
      rw [hDir_eq, Finset.mul_sum]
      have hsite_le : ∀ j ∈ Ti, νBi * hcSiteEnergy H lam j w ≤ hcBirthProb lam j := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hnotBi : ∀ I : Finset {v // v ∈ Uc F L c η}, insert j I ∉ Bi := by
          intro I hmem
          rw [Finset.mem_filter] at hmem
          rcases hj.2 with rfl | hadj
          · exact hmem.2.1 (Finset.mem_insert_self _ _)
          · exact hmem.2.2 j (Finset.mem_insert_self _ _) hadj
        have h1 :
            hcSiteEnergy H lam j w ≤
              ∑ I ∈ (indepSets H).filter (fun I => I ∈ Bi),
                hcProb H lam I * hcBirthProb lam j * (1 / νBi) ^ 2 := by
          unfold hcSiteEnergy
          calc
            ∑ I ∈ (indepSets H).filter (fun I => j ∉ I ∧ hcUnblocked H I j),
                hcProb H lam I * hcBirthProb lam j * (w (insert j I) - w I) ^ 2
                = ∑ I ∈ (indepSets H).filter (fun I => j ∉ I ∧ hcUnblocked H I j),
                    if I ∈ Bi then hcProb H lam I * hcBirthProb lam j * (1 / νBi) ^ 2 else 0 := by
                  refine Finset.sum_congr rfl fun I _ => ?_
                  have h0 : w (insert j I) = 0 := if_neg (hnotBi I)
                  rw [h0]
                  dsimp only [w]
                  split_ifs <;> ring
            _ ≤ ∑ I ∈ indepSets H,
                  if I ∈ Bi then hcProb H lam I * hcBirthProb lam j * (1 / νBi) ^ 2 else 0 := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ => ?_
                  split_ifs
                  · exact mul_nonneg (mul_nonneg (hcProb_nonneg H hlamPos I)
                      (hcBirthProb_pos hlamPos j).le) (sq_nonneg _)
                  · exact le_rfl
            _ = ∑ I ∈ (indepSets H).filter (fun I => I ∈ Bi),
                  hcProb H lam I * hcBirthProb lam j * (1 / νBi) ^ 2 :=
                  (Finset.sum_filter _ _).symm
        have hfilt : (indepSets H).filter (fun I => I ∈ Bi) = Bi := by
          ext I; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        rw [hfilt] at h1
        have h2 :
            ∑ I ∈ Bi, hcProb H lam I * hcBirthProb lam j * (1 / νBi) ^ 2 =
              hcBirthProb lam j / νBi := by
          have hr : ∑ I ∈ Bi, hcProb H lam I * hcBirthProb lam j * (1 / νBi) ^ 2 =
              (∑ I ∈ Bi, hcProb H lam I) * (hcBirthProb lam j * (1 / νBi) ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun I _ => by ring
          rw [hr]
          change νBi * (hcBirthProb lam j * (1 / νBi) ^ 2) = hcBirthProb lam j / νBi
          field_simp [hνpos.ne']
        rw [h2] at h1
        have := mul_le_mul_of_nonneg_left h1 hνpos.le
        rwa [mul_div_cancel₀ _ hνpos.ne'] at this
      have hTi_card : (Ti.card : ℝ) ≤ (Δ : ℝ) + 1 := by
        have hsub : Ti ⊆ insert iv (H.neighborFinset iv) := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          exact hj.2
        have hnat : Ti.card ≤ Δ + 1 := by
          calc
            Ti.card ≤ (insert iv (H.neighborFinset iv)).card := Finset.card_le_card hsub
            _ ≤ (H.neighborFinset iv).card + 1 := Finset.card_insert_le _ _
            _ = H.degree iv + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
            _ ≤ F.degree i + 1 := Nat.add_le_add_right (degree_induce_le F _ iv) 1
            _ ≤ Δ + 1 := Nat.add_le_add_right (hdeg i) 1
        exact_mod_cast hnat
      have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
      have hΔ100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      calc
        ∑ j ∈ Ti, νBi * hcSiteEnergy H lam j w
            ≤ ∑ j ∈ Ti, hcBirthProb lam j := Finset.sum_le_sum hsite_le
        _ ≤ ∑ _j ∈ Ti, (5 / (Δ : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact (hcBirthProb_le_self hlamPos j).trans
                ((lamTilde_le_Λcap F Δ L η j.1).trans (Λcap_bounds F Δ (by omega) hdeg j.1).2.le)
        _ = (Ti.card : ℝ) * (5 / (Δ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Δ : ℝ) + 1) * (5 / (Δ : ℝ)) := mul_le_mul_of_nonneg_right hTi_card (by positivity)
        _ ≤ 6 := by
              rw [← mul_div_assoc, div_le_iff₀ hΔpos]
              linarith
    have hEh_nn : 0 ≤ ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g) :=
      Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg H hlamPos j _
    calc
      (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m_cond - m) ^ 2)
          = (2 / ((availCard F L η i : ℝ) - 1)) * (νBi * (m_cond - m) ^ 2) := by ring
      _ ≤ (2 / ((availCard F L η i : ℝ) - 1)) *
            ((νBi * hcDirichlet H lam w) * ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hshift hνpos.le
      _ ≤ (2 / ((availCard F L η i : ℝ) - 1)) *
            (6 * ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hEw hEh_nn
      _ = (12 / ((availCard F L η i : ℝ) - 1)) *
            ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g) := by ring
  have hcomb :
      (νBi / ((availCard F L η i : ℝ) - 1)) * (m0 - m) ^ 2 ≤
        (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m0 - m_cond) ^ 2) +
          (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m_cond - m) ^ 2) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hsplit_sq (div_nonneg hνpos.le ha1_pos.le)
  exact hcomb.trans (add_le_add hterm1 hterm2)

/-- Reindexing lemma for Step 3 at a fixed site `i` and color `c`. -/
lemma step3_bad_reindexing {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < τThresh F Δ v)] (c : C) (i : V) :
    ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < τThresh F Δ i),
        (1 - pInv F L σ i) *
          (liftFc F Δ L f c σ - EvMinusC F L i c (liftFc F Δ L f c) σ) ^ 2 ≤
      ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η ∧ (availCard F L η i : ℝ) < τThresh F Δ i),
        bgWeight F Δ L c η *
          ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
              (fun I => avoidsClosedNbhd F i (liftSet I)),
              hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I) /
            ((availCard F L η i : ℝ) - 1)) *
          (fiberMean F Δ L c f (recolor η i c) - fiberMean F Δ L c f η) ^ 2 := by
  have hpt :
      ∀ σ ∈ (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < τThresh F Δ i),
        (1 - pInv F L σ i) *
          (liftFc F Δ L f c σ - EvMinusC F L i c (liftFc F Δ L f c) σ) ^ 2 ≤
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
          ∑ b ∈ (avail F L σ i).erase c,
            (fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
              (fiberMean F Δ L c f η' - fiberMean F Δ L c f (recolor η' i b)) ^ 2 := by
    intro σ hσf
    rw [Finset.mem_filter] at hσf
    rcases hσf with ⟨hσ, hσi, _⟩
    have ha1_pos := availCard_sub_one_pos hΔ hdeg hL σ i
    have hmemc : c ∈ avail F L σ i := hσi ▸ self_mem_avail hσ i
    have hcard_erase : (((avail F L σ i).erase c).card : ℝ) = (availCard F L σ i : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hmemc]
      have hpos : 1 ≤ availCard F L σ i := availCard_pos hσ i
      change ((availCard F L σ i - 1 : ℕ) : ℝ) = (availCard F L σ i : ℝ) - 1
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [liftFc_sub_EvMinusC hΔ hdeg hL f hσ hσi, mul_pow]
    let T := (((Kc c σ).erase i).powerset.sigma (fun J' => replaceSet F L c σ J')).sigma
      (fun _ => (avail F L σ i).erase c)
    have hsum1 : ∑ p ∈ T, fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1.1 /
        ((availCard F L σ i : ℝ) - 1) = 1 := by
      dsimp only [T]
      rw [Finset.sum_sigma, Finset.sum_sigma]
      have hinner : ∀ J' ∈ ((Kc c σ).erase i).powerset, ∀ η' ∈ replaceSet F L c σ J',
          ∑ _b ∈ (avail F L σ i).erase c,
            fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1) =
          fwdProbOn F Δ L σ ((Kc c σ).erase i) J' := by
        intro J' _ η' _
        rw [Finset.sum_const, nsmul_eq_mul, hcard_erase, mul_div_cancel₀ _ ha1_pos.ne']
      calc
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            ∑ _b ∈ (avail F L σ i).erase c,
              fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)
            = ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ _η' ∈ replaceSet F L c σ J',
                fwdProbOn F Δ L σ ((Kc c σ).erase i) J' :=
              Finset.sum_congr rfl fun J' hJ' => Finset.sum_congr rfl fun η' hη' =>
                hinner J' hJ' η' hη'
        _ = 1 := sum_fwdProbOn_eq_one hΔ hdeg hL hσ (Finset.erase_subset i (Kc c σ))
    have hjens := sq_sum_mul_le_sum_mul_sq T
      (w := fun p => fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1.1 / ((availCard F L σ i : ℝ) - 1))
      (x := fun p => fiberMean F Δ L c f p.1.2 - fiberMean F Δ L c f (recolor p.1.2 i p.2))
      (fun p _ => div_nonneg (fwdProbOn_nonneg hΔ hdeg hL σ _ p.1.1) ha1_pos.le) hsum1
    dsimp only [T] at hjens
    rw [Finset.sum_sigma, Finset.sum_sigma, Finset.sum_sigma, Finset.sum_sigma] at hjens
    have hcoeff_nn : 0 ≤ (1 - pInv F L σ i) * (1 - alphaProb F Δ L σ i) ^ 2 := by
      have hp1 : pInv F L σ i ≤ 1 := pInv_le_one hσ i
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hcoeff_le : (1 - pInv F L σ i) * (1 - alphaProb F Δ L σ i) ^ 2 ≤ 1 := by
      have hp0 : 0 ≤ pInv F L σ i := pInv_nonneg F L σ i
      have hα0 : 0 ≤ alphaProb F Δ L σ i := (alphaProb_pos hΔ hdeg hL σ i).le
      have hα1 : alphaProb F Δ L σ i ≤ 1 := alphaProb_le_one F Δ L σ i
      have hsq1 : (1 - alphaProb F Δ L σ i) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hsum_nn :
        0 ≤ ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
          ∑ b ∈ (avail F L σ i).erase c,
            (fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
              (fiberMean F Δ L c f η' - fiberMean F Δ L c f (recolor η' i b)) ^ 2 :=
      Finset.sum_nonneg fun J' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (div_nonneg (fwdProbOn_nonneg hΔ hdeg hL σ _ J') ha1_pos.le) (sq_nonneg _)
    calc
      (1 - pInv F L σ i) * ((1 - alphaProb F Δ L σ i) ^ 2 *
          (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            ∑ b ∈ (avail F L σ i).erase c,
              (fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
                (fiberMean F Δ L c f η' - fiberMean F Δ L c f (recolor η' i b))) ^ 2)
          = ((1 - pInv F L σ i) * (1 - alphaProb F Δ L σ i) ^ 2) *
              (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
                ∑ b ∈ (avail F L σ i).erase c,
                  (fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
                    (fiberMean F Δ L c f η' - fiberMean F Δ L c f (recolor η' i b))) ^ 2 := by ring
      _ ≤ 1 * (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            ∑ b ∈ (avail F L σ i).erase c,
              (fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
                (fiberMean F Δ L c f η' - fiberMean F Δ L c f (recolor η' i b)) ^ 2) :=
          mul_le_mul hcoeff_le hjens (sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (Finset.sum_le_sum hpt).trans_eq ?_
  -- Exact bijection between `(σ, J', η', b)` and `(η, I)`
  let Aσ := (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < τThresh F Δ i)
  let S₁ := ((Aσ.sigma (fun σ => ((Kc c σ).erase i).powerset)).sigma
    (fun p => replaceSet F L c p.1 p.2)).sigma (fun q => (avail F L q.1.1 i).erase c)
  let Aη := (Ω F L).filter (fun η => i ∈ Uc F L c η ∧ (availCard F L η i : ℝ) < τThresh F Δ i)
  let S₂ := Aη.sigma (fun η =>
    (indepSets (F.induce (Uc F L c η : Set V))).filter (fun I => avoidsClosedNbhd F i (liftSet I)))
  have hbij :
      ∑ p ∈ S₁,
          (fwdProbOn F Δ L p.1.1.1 ((Kc c p.1.1.1).erase i) p.1.1.2 /
              ((availCard F L p.1.1.1 i : ℝ) - 1)) *
            (fiberMean F Δ L c f p.1.2 - fiberMean F Δ L c f (recolor p.1.2 i p.2)) ^ 2 =
        ∑ q ∈ S₂,
          (jointWeight F Δ L c q.1 q.2 / ((availCard F L q.1 i : ℝ) - 1)) *
            (fiberMean F Δ L c f (recolor q.1 i c) - fiberMean F Δ L c f q.1) ^ 2 := by
    refine Finset.sum_bij
      (fun p _ => ⟨recolor p.1.2 i p.2, pullSet (Uc F L c (recolor p.1.2 i p.2)) p.1.1.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨⟨⟨σ, J'⟩, η'⟩, b⟩ hp
      simp only [S₁, S₂, Aσ, Aη, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
      rcases hp with ⟨⟨⟨⟨hσ, hσi, hbad⟩, hJ'⟩, hη'⟩, hb⟩
      have hJ'Kc : J' ⊆ Kc c σ := hJ'.trans (Finset.erase_subset i (Kc c σ))
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (hJ' h)).1 rfl
      have hη'Ω : η' ∈ Ω F L := replaceSet_mem_Ω hσ hJ'Kc hη'
      have hav_η'i : avail F L η' i = avail F L σ i :=
        avail_of_mem_replaceSet hσ hJ'Kc hη' ((mem_Kc_iff c σ i).mpr hσi)
      have hb_avη' : b ∈ avail F L η' i := by
        rw [hav_η'i]; exact Finset.mem_of_mem_erase hb
      have hηΩ : recolor η' i b ∈ Ω F L := recolor_mem_Ω hη'Ω hb_avη'
      have hav_ηi : avail F L (recolor η' i b) i = avail F L σ i := by
        rw [avail_recolor_same, hav_η'i]
      have hcard_ηi : availCard F L (recolor η' i b) i = availCard F L σ i := by
        unfold availCard; rw [hav_ηi]
      have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
      have hiUc : i ∈ Uc F L c (recolor η' i b) := by
        rw [mem_Uc_iff]
        refine ⟨by simpa [recolor] using hbc, ?_⟩
        rw [hav_ηi]; exact hσi ▸ self_mem_avail hσ i
      have hJ'subU : J' ⊆ Uc F L c (recolor η' i b) := by
        intro u hu
        have huUcη' : u ∈ Uc F L c η' := subset_Uc_of_mem_replaceSet hσ hJ'Kc hη' hu
        have hne : u ≠ i := (Finset.mem_erase.mp (hJ' hu)).1
        have hnadj : ¬ F.Adj i u := by
          intro hadj
          have hσu : σ u = c := (mem_Kc_iff c σ u).mp (hJ'Kc hu)
          exact (mem_Ω_iff F L σ).mp hσ |>.2 i u hadj (hσi.trans hσu.symm)
        rw [mem_Uc_iff] at huUcη' ⊢
        rw [recolor_apply_ne _ hne, avail_recolor_nonadj L hnadj]
        exact huUcη'
      refine ⟨⟨hηΩ, hiUc, by rw [hcard_ηi]; exact hbad⟩,
        pullSet_mem_indepSets_of_mem_replaceSet hσ hJ'Kc, ?_⟩
      rw [liftSet_pullSet hJ'subU]
      refine ⟨hiJ', fun u hu hadj => ?_⟩
      have hσu : σ u = c := (mem_Kc_iff c σ u).mp (hJ'Kc hu)
      exact (mem_Ω_iff F L σ).mp hσ |>.2 i u hadj (hσi.trans hσu.symm)
    · rintro ⟨⟨⟨σ₁, J₁⟩, η₁⟩, b₁⟩ hp₁ ⟨⟨⟨σ₂, J₂⟩, η₂⟩, b₂⟩ hp₂ hEq
      simp only [S₁, Aσ, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp₁ hp₂
      rcases hp₁ with ⟨⟨⟨⟨hσ₁, hσi₁, _⟩, hJ₁⟩, hη₁⟩, hb₁⟩
      rcases hp₂ with ⟨⟨⟨⟨hσ₂, hσi₂, _⟩, hJ₂⟩, hη₂⟩, hb₂⟩
      simp only [Sigma.mk.inj_iff] at hEq
      rcases hEq with ⟨hηEq, hIEq⟩
      have hiJ₁ : i ∉ J₁ := fun h => (Finset.mem_erase.mp (hJ₁ h)).1 rfl
      have hiJ₂ : i ∉ J₂ := fun h => (Finset.mem_erase.mp (hJ₂ h)).1 rfl
      have hbEq : b₁ = b₂ := by
        have := congrFun hηEq i; simpa [recolor] using this
      have hη'Eq : η₁ = η₂ := by
        ext v
        by_cases hv : v = i
        · subst hv
          rw [(mem_replaceSet_iff.mp hη₁).2 v hiJ₁, (mem_replaceSet_iff.mp hη₂).2 v hiJ₂,
            hσi₁, hσi₂]
        · have := congrFun hηEq v; simpa [recolor, hv] using this
      have hJ₁sub : J₁ ⊆ Uc F L c (recolor η₁ i b₁) := by
        intro u hu
        have huUc : u ∈ Uc F L c η₁ := subset_Uc_of_mem_replaceSet hσ₁ (hJ₁.trans (Finset.erase_subset _ _)) hη₁ hu
        have hne : u ≠ i := (Finset.mem_erase.mp (hJ₁ hu)).1
        have hnadj : ¬ F.Adj i u := fun hadj =>
          (mem_Ω_iff F L σ₁).mp hσ₁ |>.2 i u hadj (hσi₁.trans ((mem_Kc_iff c σ₁ u).mp (Finset.mem_of_mem_erase (hJ₁ hu))).symm)
        rw [mem_Uc_iff] at huUc ⊢
        rw [recolor_apply_ne _ hne, avail_recolor_nonadj L hnadj]
        exact huUc
      have hJ₂sub : J₂ ⊆ Uc F L c (recolor η₂ i b₂) := by
        intro u hu
        have huUc : u ∈ Uc F L c η₂ := subset_Uc_of_mem_replaceSet hσ₂ (hJ₂.trans (Finset.erase_subset _ _)) hη₂ hu
        have hne : u ≠ i := (Finset.mem_erase.mp (hJ₂ hu)).1
        have hnadj : ¬ F.Adj i u := fun hadj =>
          (mem_Ω_iff F L σ₂).mp hσ₂ |>.2 i u hadj (hσi₂.trans ((mem_Kc_iff c σ₂ u).mp (Finset.mem_of_mem_erase (hJ₂ hu))).symm)
        rw [mem_Uc_iff] at huUc ⊢
        rw [recolor_apply_ne _ hne, avail_recolor_nonadj L hnadj]
        exact huUc
      have hJEq : J₁ = J₂ := by
        subst hbEq; subst hη'Eq
        have hI := eq_of_heq hIEq
        have := congrArg liftSet hI
        rwa [liftSet_pullSet hJ₁sub, liftSet_pullSet hJ₂sub] at this
      have hσEq : σ₁ = σ₂ := by
        rw [← restoreColor_of_mem_replaceSet (hJ₁.trans (Finset.erase_subset _ _)) hη₁,
          ← restoreColor_of_mem_replaceSet (hJ₂.trans (Finset.erase_subset _ _)) hη₂,
          hη'Eq, hJEq]
      subst hσEq; subst hJEq; subst hη'Eq; subst hbEq; rfl
    · rintro ⟨η, I⟩ hq
      simp only [S₁, S₂, Aσ, Aη, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq ⊢
      rcases hq with ⟨⟨hη, hiUc, hbad⟩, hI, havoid⟩
      let iv : {v // v ∈ Uc F L c η} := ⟨i, hiUc⟩
      have hIubl := (avoidsClosedNbhd_iff_unblocked hiUc I).mp havoid
      have hinsI : insert iv I ∈ indepSets (F.induce (Uc F L c η : Set V)) :=
        indepSets_insert hI hIubl.2
      let η' := recolor η i c
      let σ := restoreColor c η' (liftSet I)
      have hσ_eq : σ = restoreColor c η (liftSet (insert iv I)) := by
        rw [liftSet_insert, restoreColor_insert]
        ext v
        by_cases hv : v = i
        · subst hv; simp [σ, η', iv, restoreColor, recolor]
        · by_cases hm : v ∈ liftSet I <;> simp [σ, η', iv, restoreColor, recolor, hv, hm]
      have hσΩ : σ ∈ Ω F L := by rw [hσ_eq]; exact restoreColor_mem_Ω hη hinsI
      have hσi : σ i = c := by rw [hσ_eq]; exact restoreColor_mem c η _ (by rw [liftSet_insert]; exact Finset.mem_insert_self _ _)
      have hav_σi : avail F L σ i = avail F L η i := by
        rw [hσ_eq]
        exact avail_restoreColor_eq hinsI
          (Finset.mem_union_right _ (by rw [liftSet_insert]; exact Finset.mem_insert_self _ _))
      have hcard_σi : availCard F L σ i = availCard F L η i := by
        unfold availCard; rw [hav_σi]
      have hKc_σ : Kc c σ = insert i (Kc c η ∪ liftSet I) := by
        rw [hσ_eq, Kc_restoreColor, liftSet_insert]
        ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hliftSub : liftSet I ⊆ (Kc c σ).erase i := by
        intro u hu
        rw [Finset.mem_erase, hKc_σ]
        exact ⟨fun hEq => havoid.1 (hEq ▸ hu), Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)⟩
      refine ⟨⟨⟨⟨σ, liftSet I⟩, η'⟩, η i⟩, ?_, ?_⟩
      · refine ⟨⟨⟨⟨hσΩ, hσi, by rw [hcard_σi]; exact hbad⟩, hliftSub⟩, ?_⟩, ?_⟩
        · rw [mem_replaceSet_iff]
          refine ⟨fun u hu => ?_, fun u hu => ?_⟩
          · dsimp only at hu ⊢
            have hne : u ≠ i := fun hEq => havoid.1 (hEq ▸ hu)
            have huU : u ∈ Uc F L c η := liftSet_subset I hu
            dsimp only [η']
            rw [recolor_apply_ne _ hne, Finset.mem_erase]
            refine ⟨((mem_Uc_iff F L c η u).mp huU).1, ?_⟩
            have hav_σu : avail F L σ u = avail F L η u := by
              rw [hσ_eq]
              exact avail_restoreColor_eq hinsI
                (Finset.mem_union_right _ (by rw [liftSet_insert]; exact Finset.mem_insert_of_mem hu))
            rw [hav_σu]; exact self_mem_avail hη u
          · exact (restoreColor_notMem c η' (liftSet I) hu).symm
        · rw [hav_σi, Finset.mem_erase]
          exact ⟨((mem_Uc_iff F L c η i).mp hiUc).1, self_mem_avail hη i⟩
      · have hback : recolor η' i (η i) = η := by
          dsimp only [η']; rw [recolor_same, recolor_self]
        refine Sigma.ext hback ?_
        rw [hback]
        exact heq_of_eq (pullSet_liftSet I)
    · rintro ⟨⟨⟨σ, J'⟩, η'⟩, b⟩ hp
      simp only [S₁, Aσ, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
      rcases hp with ⟨⟨⟨⟨hσ, hσi, _⟩, hJ'⟩, hη'⟩, hb⟩
      have hJ'Kc : J' ⊆ Kc c σ := hJ'.trans (Finset.erase_subset i (Kc c σ))
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (hJ' h)).1 rfl
      let η := recolor η' i b
      have hη'back : recolor η i c = η' := by
        ext v
        by_cases hv : v = i
        · subst hv; rw [recolor_apply_self, (mem_replaceSet_iff.mp hη').2 v hiJ', hσi]
        · simp [η, recolor, hv]
      have hcard_ηi : availCard F L η i = availCard F L σ i := by
        unfold availCard
        rw [avail_recolor_same, avail_of_mem_replaceSet hσ hJ'Kc hη' ((mem_Kc_iff c σ i).mpr hσi)]
      have hJ'subU : J' ⊆ Uc F L c η := by
        intro u hu
        have huUc : u ∈ Uc F L c η' := subset_Uc_of_mem_replaceSet hσ hJ'Kc hη' hu
        have hne : u ≠ i := (Finset.mem_erase.mp (hJ' hu)).1
        have hnadj : ¬ F.Adj i u := fun hadj =>
          (mem_Ω_iff F L σ).mp hσ |>.2 i u hadj (hσi.trans ((mem_Kc_iff c σ u).mp (hJ'Kc hu)).symm)
        rw [mem_Uc_iff] at huUc ⊢
        dsimp only [η]
        rw [recolor_apply_ne _ hne, avail_recolor_nonadj L hnadj]
        exact huUc
      have hKc_η : Kc c η = (Kc c σ).erase i \ J' := by
        have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
        ext u
        simp only [mem_Kc_iff, Finset.mem_sdiff, Finset.mem_erase]
        by_cases hui : u = i
        · subst hui; simp [η, recolor, hbc]
        · have := Finset.ext_iff.mp (Kc_of_mem_replaceSet hη') u
          simp only [mem_Kc_iff, Finset.mem_sdiff] at this
          simp [η, recolor, hui, this]
      have hwt :
          fwdProbOn F Δ L σ ((Kc c σ).erase i) J' =
            jointWeight F Δ L c η (pullSet (Uc F L c η) J') := by
        unfold fwdProbOn jointWeight kcFactor hcWeight
        rw [hKc_η]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hkEr : k ∈ (Kc c σ).erase i := (Finset.mem_sdiff.mp hk).1
          have hkKc : k ∈ Kc c σ := Finset.mem_of_mem_erase hkEr
          have hnadj : ¬ F.Adj i k := fun hadj =>
            (mem_Ω_iff F L σ).mp hσ |>.2 i k hadj (hσi.trans ((mem_Kc_iff c σ k).mp hkKc).symm)
          have hav : availCard F L η k = availCard F L σ k := by
            unfold availCard
            rw [avail_recolor_nonadj L hnadj, avail_of_mem_replaceSet hσ hJ'Kc hη' hkKc]
          simp only [alphaProb, hav]
        · have hprod_map :
              ∏ u ∈ pullSet (Uc F L c η) J', fiberLam F Δ L c η u =
                ∏ k ∈ J', lamTilde F Δ L η k := by
            have h1 : ∏ k ∈ liftSet (pullSet (Uc F L c η) J'), lamTilde F Δ L η k =
                ∏ u ∈ pullSet (Uc F L c η) J', lamTilde F Δ L η u.1 := by
              unfold liftSet; rw [Finset.prod_map]; rfl
            rw [liftSet_pullSet hJ'subU] at h1
            exact h1.symm
          rw [hprod_map]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkKc : k ∈ Kc c σ := hJ'Kc hk
          have hnadj : ¬ F.Adj i k := fun hadj =>
            (mem_Ω_iff F L σ).mp hσ |>.2 i k hadj (hσi.trans ((mem_Kc_iff c σ k).mp hkKc).symm)
          have hav : availCard F L η k = availCard F L σ k := by
            unfold availCard
            rw [avail_recolor_nonadj L hnadj, avail_of_mem_replaceSet hσ hJ'Kc hη' hkKc]
          simp only [lamTilde, hav]
      rw [hη'back, hcard_ηi, hwt]
  have hS1 :
      ∑ p ∈ S₁,
          (fwdProbOn F Δ L p.1.1.1 ((Kc c p.1.1.1).erase i) p.1.1.2 /
              ((availCard F L p.1.1.1 i : ℝ) - 1)) *
            (fiberMean F Δ L c f p.1.2 - fiberMean F Δ L c f (recolor p.1.2 i p.2)) ^ 2 =
        ∑ σ ∈ Aσ, ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
          ∑ b ∈ (avail F L σ i).erase c,
            (fwdProbOn F Δ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
              (fiberMean F Δ L c f η' - fiberMean F Δ L c f (recolor η' i b)) ^ 2 := by
    dsimp only [S₁]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  have hS2 :
      ∑ q ∈ S₂,
          (jointWeight F Δ L c q.1 q.2 / ((availCard F L q.1 i : ℝ) - 1)) *
            (fiberMean F Δ L c f (recolor q.1 i c) - fiberMean F Δ L c f q.1) ^ 2 =
        ∑ η ∈ Aη,
          bgWeight F Δ L c η *
            ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                (fun I => avoidsClosedNbhd F i (liftSet I)),
                hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I) /
              ((availCard F L η i : ℝ) - 1)) *
            (fiberMean F Δ L c f (recolor η i c) - fiberMean F Δ L c f η) ^ 2 := by
    dsimp only [S₂]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hpull :
        ∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
            (fun I => avoidsClosedNbhd F i (liftSet I)), jointWeight F Δ L c η I =
          bgWeight F Δ L c η *
            ∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
              (fun I => avoidsClosedNbhd F i (liftSet I)),
              hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => jointWeight_eq_bgWeight_mul_hcProb hΔ hdeg hL c η I
    rw [hpull]
    ring
  rw [← hS1, hbij, hS2]

/-- **Step 3 (Bad-vertex mean energy, eq. (eq:lift-bad))**:
`∑_c M_c^{bad}(f_c, f_c) ≤ (120 / θ²) * ⟨f, L f⟩`. -/
lemma step3_bad_mean_energy {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    {L : V → Finset C} (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < τThresh F Δ v)] :
    ∑ c ∈ colorUniv L,
      McPred F L (fun σ v => (availCard F L σ v : ℝ) < τThresh F Δ v) c
        (liftFc F Δ L f c) (liftFc F Δ L f c) ≤
      (120 / (thetaParam C_hc) ^ 2) * finInner (Ω F L) f (Lop F L f) := by
  have hθpos : 0 < thetaParam C_hc := thetaParam_pos C_hc
  have hθlt : thetaParam C_hc < 1 := thetaParam_lt_one C_hc_nonneg
  have hper_c : ∀ c : C,
      McPred F L (fun σ v => (availCard F L σ v : ℝ) < τThresh F Δ v) c
          (liftFc F Δ L f c) (liftFc F Δ L f c) ≤
        (4 + 55 / (thetaParam C_hc) ^ 2) * finInner (Ω F L) f (Lc F L c f) := by
    intro c
    have hsum_unnorm :
        ∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < τThresh F Δ i),
            (1 - pInv F L σ i) *
              (liftFc F Δ L f c σ - EvMinusC F L i c (liftFc F Δ L f c) σ) ^ 2 ≤
          (4 + 55 / (thetaParam C_hc) ^ 2) *
            ∑ η ∈ Ω F L, bgWeight F Δ L c η *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I))) := by
      have hreind := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        step3_bad_reindexing hΔ hdeg hL f c i
      refine hreind.trans ?_
      -- Swap `∑ i` and `∑ η`
      have hswap :
          ∑ i : V, ∑ η ∈ (Ω F L).filter
              (fun η => i ∈ Uc F L c η ∧ (availCard F L η i : ℝ) < τThresh F Δ i),
              bgWeight F Δ L c η *
                ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                    (fun I => avoidsClosedNbhd F i (liftSet I)),
                    hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I) /
                  ((availCard F L η i : ℝ) - 1)) *
                (fiberMean F Δ L c f (recolor η i c) - fiberMean F Δ L c f η) ^ 2 =
          ∑ η ∈ Ω F L, bgWeight F Δ L c η *
            ∑ iv : {v // v ∈ Uc F L c η},
              if (availCard F L η iv.1 : ℝ) < τThresh F Δ iv.1 then
                ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                    (fun I => iv ∉ I ∧ hcUnblocked (F.induce (Uc F L c η : Set V)) I iv),
                    hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I) /
                  ((availCard F L η iv.1 : ℝ) - 1)) *
                (fiberMean F Δ L c f (recolor η iv.1 c) - fiberMean F Δ L c f η) ^ 2
              else 0 := by
        conv_lhs => arg 2; ext i; rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.mul_sum]
        have h1 :
            ∑ i : V,
              (if i ∈ Uc F L c η ∧ (availCard F L η i : ℝ) < τThresh F Δ i then
                bgWeight F Δ L c η *
                  ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                      (fun I => avoidsClosedNbhd F i (liftSet I)),
                      hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I) /
                    ((availCard F L η i : ℝ) - 1)) *
                  (fiberMean F Δ L c f (recolor η i c) - fiberMean F Δ L c f η) ^ 2
              else 0) =
            ∑ i ∈ Uc F L c η,
              if (availCard F L η i : ℝ) < τThresh F Δ i then
                bgWeight F Δ L c η *
                  ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                      (fun I => avoidsClosedNbhd F i (liftSet I)),
                      hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I) /
                    ((availCard F L η i : ℝ) - 1)) *
                  (fiberMean F Δ L c f (recolor η i c) - fiberMean F Δ L c f η) ^ 2
              else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h1]
        symm
        refine Finset.sum_bij (fun iv _ => iv.1) ?_ ?_ ?_ ?_
        · intro iv _; exact iv.2
        · intro iv₁ _ iv₂ _ h; exact Subtype.ext h
        · intro i hi; exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
        · intro iv _
          split_ifs with hbad
          · rw [← mul_assoc]
            refine congrArg (fun S => bgWeight F Δ L c η * (S / ((availCard F L η iv.1 : ℝ) - 1)) *
              (fiberMean F Δ L c f (recolor η iv.1 c) - fiberMean F Δ L c f η) ^ 2) ?_
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext I
            simp only [Finset.mem_filter, avoidsClosedNbhd_iff_unblocked iv.2, Subtype.coe_eta]
          · simp
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      have hWnn : 0 ≤ bgWeight F Δ L c η := bgWeight_nonneg hΔ hdeg hL c η
      let H := F.induce (Uc F L c η : Set V)
      let lam := fiberLam F Δ L c η
      let g : Finset {v // v ∈ Uc F L c η} → ℝ := fun I => f (restoreColor c η (liftSet I))
      have hlamPos : ∀ u, 0 < lam u := fiberLam_pos hΔ hdeg hL c η
      have hlamCap : ∀ u, 0 < lam u ∧ lam u ≤ Λcap F Δ u.1 :=
        fun u => ⟨hlamPos u, lamTilde_le_Λcap F Δ L η u.1⟩
      have hfiber_sum :
          ∑ iv : {v // v ∈ Uc F L c η},
              (if (availCard F L η iv.1 : ℝ) < τThresh F Δ iv.1 then
                ((∑ I ∈ (indepSets H).filter (fun I => iv ∉ I ∧ hcUnblocked H I iv),
                    hcProb H lam I) / ((availCard F L η iv.1 : ℝ) - 1)) *
                  (fiberMean F Δ L c f (recolor η iv.1 c) - fiberMean F Δ L c f η) ^ 2
              else 0) ≤
            (4 + 55 / (thetaParam C_hc) ^ 2) * hcDirichlet H lam g := by
        have hstep_pt :
            ∑ iv : {v // v ∈ Uc F L c η},
                (if (availCard F L η iv.1 : ℝ) < τThresh F Δ iv.1 then
                  ((∑ I ∈ (indepSets H).filter (fun I => iv ∉ I ∧ hcUnblocked H I iv),
                      hcProb H lam I) / ((availCard F L η iv.1 : ℝ) - 1)) *
                    (fiberMean F Δ L c f (recolor η iv.1 c) - fiberMean F Δ L c f η) ^ 2
                else 0) ≤
              ∑ iv : {v // v ∈ Uc F L c η},
                (4 * hcSiteEnergy H lam iv g +
                  (12 / ((Δ : ℝ) / 4 - 1)) *
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j),
                      hcSiteEnergy H lam j (hcPoisson H lam g)) := by
          refine Finset.sum_le_sum fun iv _ => ?_
          have hΔ100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          have hden_pos : 0 < (Δ : ℝ) / 4 - 1 := by linarith
          split_ifs with hbad
          · have hpt := step3_fiber_pointwise hΔ hdeg hL f iv.2 hbad
            refine hpt.trans (add_le_add le_rfl ?_)
            have ha_ge : (Δ : ℝ) / 4 - 1 ≤ (availCard F L η iv.1 : ℝ) - 1 := by
              linarith [availCard_ge_quarter_Delta hdeg hL η iv.1]
            have hfrac : 12 / ((availCard F L η iv.1 : ℝ) - 1) ≤ 12 / ((Δ : ℝ) / 4 - 1) :=
              div_le_div_of_nonneg_left (by norm_num) hden_pos ha_ge
            exact mul_le_mul_of_nonneg_right hfrac
              (Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg H hlamPos j _)
          · refine add_nonneg (mul_nonneg (by norm_num) (hcSiteEnergy_nonneg H hlamPos iv g))
              (mul_nonneg (div_nonneg (by norm_num) hden_pos.le)
                (Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg H hlamPos j _))
        have hsum_deg :
            ∑ iv : {v // v ∈ Uc F L c η},
                ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j),
                  hcSiteEnergy H lam j (hcPoisson H lam g) ≤
              ((Δ : ℝ) + 1) * hcDirichlet H lam (hcPoisson H lam g) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          unfold hcDirichlet
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hcSiteEnergy_nonneg H hlamPos j _)
          have hsub : Finset.univ.filter (fun iv : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j) ⊆
              insert j (H.neighborFinset j) := by
            intro iv hiv
            rw [Finset.mem_filter] at hiv
            rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            rcases hiv.2 with rfl | hadj
            · exact Or.inl rfl
            · exact Or.inr hadj.symm
          have hnat : (Finset.univ.filter (fun iv : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j)).card ≤ Δ + 1 := by
            calc
              _ ≤ (insert j (H.neighborFinset j)).card := Finset.card_le_card hsub
              _ ≤ (H.neighborFinset j).card + 1 := Finset.card_insert_le _ _
              _ = H.degree j + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
              _ ≤ F.degree j.1 + 1 := Nat.add_le_add_right (degree_induce_le F _ j) 1
              _ ≤ Δ + 1 := Nat.add_le_add_right (hdeg j.1) 1
          exact_mod_cast hnat
        have hconst55 : (12 / ((Δ : ℝ) / 4 - 1)) * ((Δ : ℝ) + 1) ≤ 55 := by
          have hΔ100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          have hden : 0 < (Δ : ℝ) / 4 - 1 := by linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hden]
          linarith
        have hpois := hcDirichlet_hcPoisson_le H hlamPos hθpos
          (fun h => fiber_hc_gap F Δ (by omega) hdeg hpad (Uc F L c η) lam hlamCap h) g
        have hΔ100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
        have hden : 0 < (Δ : ℝ) / 4 - 1 := by linarith
        calc
          _ ≤ ∑ iv : {v // v ∈ Uc F L c η},
                (4 * hcSiteEnergy H lam iv g +
                  (12 / ((Δ : ℝ) / 4 - 1)) *
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j),
                      hcSiteEnergy H lam j (hcPoisson H lam g)) := hstep_pt
          _ = 4 * hcDirichlet H lam g +
                (12 / ((Δ : ℝ) / 4 - 1)) *
                  ∑ iv : {v // v ∈ Uc F L c η},
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j),
                      hcSiteEnergy H lam j (hcPoisson H lam g) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                rfl
          _ ≤ 4 * hcDirichlet H lam g +
                (12 / ((Δ : ℝ) / 4 - 1)) * (((Δ : ℝ) + 1) * hcDirichlet H lam (hcPoisson H lam g)) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_deg (by positivity))
          _ = 4 * hcDirichlet H lam g +
                ((12 / ((Δ : ℝ) / 4 - 1)) * ((Δ : ℝ) + 1)) * hcDirichlet H lam (hcPoisson H lam g) := by
                ring
          _ ≤ 4 * hcDirichlet H lam g + 55 * hcDirichlet H lam (hcPoisson H lam g) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst55
                  (hcDirichlet_nonneg H hlamPos _))
          _ ≤ 4 * hcDirichlet H lam g + 55 * ((1 / (thetaParam C_hc) ^ 2) * hcDirichlet H lam g) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hpois (by norm_num))
          _ = (4 + 55 / (thetaParam C_hc) ^ 2) * hcDirichlet H lam g := by ring
      calc
        bgWeight F Δ L c η * _ ≤ bgWeight F Δ L c η * ((4 + 55 / (thetaParam C_hc) ^ 2) * hcDirichlet H lam g) :=
          mul_le_mul_of_nonneg_left hfiber_sum hWnn
        _ = (4 + 55 / (thetaParam C_hc) ^ 2) * (bgWeight F Δ L c η * hcDirichlet H lam g) := by ring
    have hcomp := step1_fiber_energy_compression hΔ hdeg hL f c
    have hcomb := hsum_unnorm.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))
    rw [card_mul_finInner_Lc_eq]
    unfold McPred finE
    rw [← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hrewrite :
        ∑ v : V, ∑ σ ∈ Ω F L,
            (if σ v = c ∧ (availCard F L σ v : ℝ) < τThresh F Δ v then
              (1 - pInv F L σ v) *
                (liftFc F Δ L f c σ - EvMinusC F L v c (liftFc F Δ L f c) σ) *
                (liftFc F Δ L f c σ - EvMinusC F L v c (liftFc F Δ L f c) σ)
            else 0) =
          ∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < τThresh F Δ i),
            (1 - pInv F L σ i) *
              (liftFc F Δ L f c σ - EvMinusC F L i c (liftFc F Δ L f c) σ) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
    rw [hrewrite]
    exact hcomb
  have hDnn : 0 ≤ finInner (Ω F L) f (Lop F L f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg (Ω F L) _
  have hconst120 : 2 * (4 + 55 / (thetaParam C_hc) ^ 2) ≤ 120 / (thetaParam C_hc) ^ 2 := by
    have hθ2 : 0 < (thetaParam C_hc) ^ 2 := sq_pos_of_pos hθpos
    have hθ2_le : (thetaParam C_hc) ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ hθ2]
    have h1 : 2 * (4 + 55 / (thetaParam C_hc) ^ 2) * (thetaParam C_hc) ^ 2 =
        8 * (thetaParam C_hc) ^ 2 + 110 := by
      field_simp [hθ2.ne']
      ring
    linarith
  calc
    ∑ c ∈ colorUniv L,
        McPred F L (fun σ v => (availCard F L σ v : ℝ) < τThresh F Δ v) c
          (liftFc F Δ L f c) (liftFc F Δ L f c)
        ≤ ∑ c ∈ colorUniv L, (4 + 55 / (thetaParam C_hc) ^ 2) * finInner (Ω F L) f (Lc F L c f) :=
          Finset.sum_le_sum fun c _ => hper_c c
    _ = (4 + 55 / (thetaParam C_hc) ^ 2) * ∑ c ∈ colorUniv L, finInner (Ω F L) f (Lc F L c f) :=
          (Finset.mul_sum _ _ _).symm
    _ = (4 + 55 / (thetaParam C_hc) ^ 2) * (2 * finInner (Ω F L) f (Lop F L f)) := by
          congr 1
          rw [← finInner_sum_right,
            finInner_congr_right (Ω F L) (fun σ hσ => sum_Lc_eq_two_Lop F L f σ hσ),
            finInner_smul_right]
    _ = (2 * (4 + 55 / (thetaParam C_hc) ^ 2)) * finInner (Ω F L) f (Lop F L f) := by ring
    _ ≤ (120 / (thetaParam C_hc) ^ 2) * finInner (Ω F L) f (Lop F L f) :=
          mul_le_mul_of_nonneg_right hconst120 hDnn

/-! ### Section 6: Step 4 — Variance Sensitivity -/

/-- Recoloring `i ∈ U_c(η)` to a non-`c` available color `d` preserves `K_c`, `U_c`, and `kcFactor`. -/
lemma Kc_Uc_kcFactor_recolor_ne_c {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η)
    {d : C} (hd : d ∈ (avail F L η i).erase c) :
    Kc c (recolor η i d) = Kc c η ∧
    Uc F L c (recolor η i d) = Uc F L c η ∧
    kcFactor F Δ L c (recolor η i d) = kcFactor F Δ L c η := by
  have hηic : η i ≠ c := ((mem_Uc_iff F L c η i).mp hi).1
  have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
  have hKc : Kc c (recolor η i d) = Kc c η := by
    ext u
    simp only [mem_Kc_iff]
    by_cases hui : u = i
    · subst hui; simp [recolor, hηic, hdc]
    · simp [recolor, hui]
  have hUc : Uc F L c (recolor η i d) = Uc F L c η := by
    ext u
    simp only [mem_Uc_iff]
    by_cases hui : u = i
    · subst hui; rw [avail_recolor_same]; simp [recolor, hηic, hdc]
    · constructor
      · rintro ⟨hu1, hu2⟩
        rw [recolor_apply_ne _ hui] at hu1
        refine ⟨hu1, ?_⟩
        rw [avail, Finset.mem_filter] at hu2 ⊢
        refine ⟨hu2.1, fun w huw => ?_⟩
        by_cases hwi : w = i
        · subst hwi; exact hηic
        · have := hu2.2 w huw; rwa [recolor_apply_ne _ hwi] at this
      · rintro ⟨hu1, hu2⟩
        refine ⟨by simpa [recolor, hui] using hu1, ?_⟩
        rw [avail, Finset.mem_filter] at hu2 ⊢
        refine ⟨hu2.1, fun w huw => ?_⟩
        by_cases hwi : w = i
        · subst hwi; simpa [recolor] using hdc
        · simpa [recolor, hwi] using hu2.2 w huw
  have hkcF : kcFactor F Δ L c (recolor η i d) = kcFactor F Δ L c η := by
    unfold kcFactor
    rw [hKc]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkc : η k = c := (mem_Kc_iff c η k).mp hk
    have hnadj : ¬ F.Adj i k := by
      intro hadj
      have hcav := ((mem_Uc_iff F L c η i).mp hi).2
      rw [avail, Finset.mem_filter] at hcav
      exact hcav.2 k hadj hkc
    have hav := availCard_recolor_nonadj L hnadj η d
    simp only [alphaProb, hav]
  exact ⟨hKc, hUc, hkcF⟩

/-- **Step 4a (Coupling inequality for `V_c(f - f_c)`, eq. (4.4))**. -/
lemma step4_var_couple {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (f : (V → C) → ℝ) (c : C) :
    ∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c),
        (1 - pInv F L σ i) *
          CovMinusC F L i c (fun τ => f τ - liftFc F Δ L f c τ)
            (fun τ => f τ - liftFc F Δ L f c τ) σ ≤
      ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            (hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) +
              (fiberMean F Δ L c f (recolor η i d) -
                hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                  (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2) := by
  refine Finset.sum_le_sum fun i _ => ?_
  set h : (V → C) → ℝ := fun τ => f τ - liftFc F Δ L f c τ
  have hpt :
      ∀ σ ∈ (Ω F L).filter (fun σ => σ i = c),
        (1 - pInv F L σ i) * CovMinusC F L i c h h σ ≤
        ∑ b₁ ∈ (avail F L σ i).erase c, ∑ b₂ ∈ ((avail F L σ i).erase c).erase b₁,
          ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
              fwdProbOn F Δ L σ ((Kc c σ).erase i) J' *
              ((f (recolor σ i b₁) - fiberMean F Δ L c f (recolor η' i b₁)) -
                (f (recolor σ i b₂) - fiberMean F Δ L c f (recolor η' i b₂))) ^ 2 := by
    intro σ hσf
    rw [Finset.mem_filter] at hσf
    rcases hσf with ⟨hσ, hσi⟩
    have ha1_pos := availCard_sub_one_pos hΔ hdeg hL σ i
    have ha_pos : (0 : ℝ) < (availCard F L σ i : ℝ) := by linarith
    have hmemc : c ∈ avail F L σ i := hσi ▸ self_mem_avail hσ i
    have hcard_erase : (((avail F L σ i).erase c).card : ℝ) = (availCard F L σ i : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hmemc]
      have hpos : 1 ≤ availCard F L σ i := availCard_pos hσ i
      change ((availCard F L σ i - 1 : ℕ) : ℝ) = (availCard F L σ i : ℝ) - 1
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hAne : ((avail F L σ i).erase c).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (((avail F L σ i).erase c).card : ℝ) := by linarith
      exact_mod_cast this
    have hcov_eq :
        (1 - pInv F L σ i) * CovMinusC F L i c h h σ =
          ∑ b₁ ∈ (avail F L σ i).erase c, ∑ b₂ ∈ ((avail F L σ i).erase c).erase b₁,
            (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
              (h (recolor σ i b₁) - h (recolor σ i b₂)) ^ 2 := by
      unfold CovMinusC EvMinusC
      rw [if_pos hσi, if_pos hσi]
      have hsq :
          ∑ b ∈ (avail F L σ i).erase c,
              (h (recolor σ i b) -
                (∑ b' ∈ (avail F L σ i).erase c, h (recolor σ i b')) /
                  ((availCard F L σ i : ℝ) - 1)) *
              (h (recolor σ i b) -
                (∑ b' ∈ (avail F L σ i).erase c, h (recolor σ i b')) /
                  ((availCard F L σ i : ℝ) - 1)) =
            ∑ b ∈ (avail F L σ i).erase c,
              (h (recolor σ i b) -
                (∑ b' ∈ (avail F L σ i).erase c, h (recolor σ i b')) /
                  (((avail F L σ i).erase c).card : ℝ)) ^ 2 := by
        rw [hcard_erase]
        refine Finset.sum_congr rfl fun b _ => (sq _).symm
      rw [hsq, ← hcard_erase, sum_sq_sub_avg_eq_half_pair _ hAne (fun b => h (recolor σ i b)),
        hcard_erase]
      have hp_rel :
          (1 - pInv F L σ i) / (2 * ((availCard F L σ i : ℝ) - 1) ^ 2) =
            pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1)) := by
        unfold pInv
        field_simp [ha_pos.ne', ha1_pos.ne']
      rw [mul_div_assoc', ← div_mul_eq_mul_div, hp_rel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.mul_sum _ _ _
    rw [hcov_eq]
    refine Finset.sum_le_sum fun b₁ hb₁ => Finset.sum_le_sum fun b₂ hb₂ => ?_
    have hb₂' : b₂ ∈ (avail F L σ i).erase c := Finset.mem_of_mem_erase hb₂
    let T := ((Kc c σ).erase i).powerset.sigma (fun J' => replaceSet F L c σ J')
    have hsum1 : ∑ p ∈ T, fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1 = 1 := by
      dsimp only [T]
      rw [Finset.sum_sigma]
      exact sum_fwdProbOn_eq_one hΔ hdeg hL hσ (Finset.erase_subset i (Kc c σ))
    have hdiff :
        h (recolor σ i b₁) - h (recolor σ i b₂) =
          ∑ p ∈ T, fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1 *
            ((f (recolor σ i b₁) - fiberMean F Δ L c f (recolor p.2 i b₁)) -
              (f (recolor σ i b₂) - fiberMean F Δ L c f (recolor p.2 i b₂))) := by
      dsimp only [h]
      rw [liftFc_recolor hσ hσi hb₁, liftFc_recolor hσ hσi hb₂']
      have h1 :
          ∑ p ∈ T, fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1 *
              ((f (recolor σ i b₁) - fiberMean F Δ L c f (recolor p.2 i b₁)) -
                (f (recolor σ i b₂) - fiberMean F Δ L c f (recolor p.2 i b₂))) =
            (∑ p ∈ T, fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1) *
              (f (recolor σ i b₁) - f (recolor σ i b₂)) -
            (∑ p ∈ T, fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1 *
              fiberMean F Δ L c f (recolor p.2 i b₁)) +
            (∑ p ∈ T, fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1 *
              fiberMean F Δ L c f (recolor p.2 i b₂)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1, hsum1, one_mul]
      dsimp only [T]
      rw [Finset.sum_sigma, Finset.sum_sigma]
      ring
    have hjens := sq_sum_mul_le_sum_mul_sq T
      (w := fun p => fwdProbOn F Δ L σ ((Kc c σ).erase i) p.1)
      (x := fun p => (f (recolor σ i b₁) - fiberMean F Δ L c f (recolor p.2 i b₁)) -
        (f (recolor σ i b₂) - fiberMean F Δ L c f (recolor p.2 i b₂)))
      (fun p _ => fwdProbOn_nonneg hΔ hdeg hL σ _ p.1) hsum1
    rw [← hdiff] at hjens
    dsimp only [T] at hjens
    rw [Finset.sum_sigma] at hjens
    have hcoeff_nn : 0 ≤ pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1)) :=
      div_nonneg (pInv_nonneg F L σ i) (by linarith)
    calc
      (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
          (h (recolor σ i b₁) - h (recolor σ i b₂)) ^ 2
          ≤ (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
              ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
                fwdProbOn F Δ L σ ((Kc c σ).erase i) J' *
                  ((f (recolor σ i b₁) - fiberMean F Δ L c f (recolor η' i b₁)) -
                    (f (recolor σ i b₂) - fiberMean F Δ L c f (recolor η' i b₂))) ^ 2 :=
            mul_le_mul_of_nonneg_left hjens hcoeff_nn
      _ = ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
              fwdProbOn F Δ L σ ((Kc c σ).erase i) J' *
              ((f (recolor σ i b₁) - fiberMean F Δ L c f (recolor η' i b₁)) -
                (f (recolor σ i b₂) - fiberMean F Δ L c f (recolor η' i b₂))) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun η' _ => by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  -- Exact bijection `(σ, b₁, b₂, J', η') ↔ (η, d, I)` with `I ∈ B_i(η)`
  let Aσ := (Ω F L).filter (fun σ => σ i = c)
  let S₁ := (((Aσ.sigma (fun σ => (avail F L σ i).erase c)).sigma
    (fun p => ((avail F L p.1 i).erase c).erase p.2)).sigma
    (fun q => ((Kc c q.1.1).erase i).powerset)).sigma
    (fun r => replaceSet F L c r.1.1.1 r.2)
  let Aη := (Ω F L).filter (fun η => i ∈ Uc F L c η)
  let S₂ := (Aη.sigma (fun η => ((avail F L η i).erase c).erase (η i))).sigma
    (fun p => (indepSets (F.induce (Uc F L c p.1 : Set V))).filter
      (fun I => avoidsClosedNbhd F i (liftSet I)))
  have hbij :
      ∑ r ∈ S₁,
          (pInv F L r.1.1.1.1 i / (2 * ((availCard F L r.1.1.1.1 i : ℝ) - 1))) *
            fwdProbOn F Δ L r.1.1.1.1 ((Kc c r.1.1.1.1).erase i) r.1.2 *
            ((f (recolor r.1.1.1.1 i r.1.1.1.2) - fiberMean F Δ L c f (recolor r.2 i r.1.1.1.2)) -
              (f (recolor r.1.1.1.1 i r.1.1.2) - fiberMean F Δ L c f (recolor r.2 i r.1.1.2))) ^ 2 =
        ∑ q ∈ S₂,
          (pInv F L q.1.1 i / (2 * ((availCard F L q.1.1 i : ℝ) - 1))) *
            jointWeight F Δ L c q.1.1 q.2 *
            ((f (restoreColor c q.1.1 (liftSet q.2)) - fiberMean F Δ L c f q.1.1) -
              (f (restoreColor c (recolor q.1.1 i q.1.2) (liftSet q.2)) -
                fiberMean F Δ L c f (recolor q.1.1 i q.1.2))) ^ 2 := by
    refine Finset.sum_bij
      (fun r _ => ⟨⟨recolor r.2 i r.1.1.1.2, r.1.1.2⟩,
        pullSet (Uc F L c (recolor r.2 i r.1.1.1.2)) r.1.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨⟨⟨⟨σ, b₁⟩, b₂⟩, J'⟩, η'⟩ hr
      simp only [S₁, S₂, Aσ, Aη, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hr ⊢
      rcases hr with ⟨⟨⟨⟨⟨hσ, hσi⟩, hb₁⟩, hb₂⟩, hJ'⟩, hη'⟩
      have hJ'Kc : J' ⊆ Kc c σ := hJ'.trans (Finset.erase_subset i (Kc c σ))
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (hJ' h)).1 rfl
      have hη'Ω : η' ∈ Ω F L := replaceSet_mem_Ω hσ hJ'Kc hη'
      have hav_η'i : avail F L η' i = avail F L σ i :=
        avail_of_mem_replaceSet hσ hJ'Kc hη' ((mem_Kc_iff c σ i).mpr hσi)
      have hb₁_av : b₁ ∈ avail F L η' i := by rw [hav_η'i]; exact Finset.mem_of_mem_erase hb₁
      have hηΩ : recolor η' i b₁ ∈ Ω F L := recolor_mem_Ω hη'Ω hb₁_av
      have hav_ηi : avail F L (recolor η' i b₁) i = avail F L σ i := by
        rw [avail_recolor_same, hav_η'i]
      have hb₁c : b₁ ≠ c := (Finset.mem_erase.mp hb₁).1
      have hiUc : i ∈ Uc F L c (recolor η' i b₁) := by
        rw [mem_Uc_iff]
        refine ⟨by simpa [recolor] using hb₁c, ?_⟩
        rw [hav_ηi]; exact hσi ▸ self_mem_avail hσ i
      have hJ'subU : J' ⊆ Uc F L c (recolor η' i b₁) := by
        intro u hu
        have huUc : u ∈ Uc F L c η' := subset_Uc_of_mem_replaceSet hσ hJ'Kc hη' hu
        have hne : u ≠ i := (Finset.mem_erase.mp (hJ' hu)).1
        have hnadj : ¬ F.Adj i u := fun hadj =>
          (mem_Ω_iff F L σ).mp hσ |>.2 i u hadj (hσi.trans ((mem_Kc_iff c σ u).mp (hJ'Kc hu)).symm)
        rw [mem_Uc_iff] at huUc ⊢
        rw [recolor_apply_ne _ hne, avail_recolor_nonadj L hnadj]
        exact huUc
      refine ⟨⟨⟨hηΩ, hiUc⟩, ?_⟩, pullSet_mem_indepSets_of_mem_replaceSet hσ hJ'Kc, ?_⟩
      · rw [hav_ηi, recolor_apply_self]; exact hb₂
      · rw [liftSet_pullSet hJ'subU]
        refine ⟨hiJ', fun u hu hadj => ?_⟩
        exact (mem_Ω_iff F L σ).mp hσ |>.2 i u hadj
          (hσi.trans ((mem_Kc_iff c σ u).mp (hJ'Kc hu)).symm)
    · rintro ⟨⟨⟨⟨σ₁, b₁₁⟩, b₂₁⟩, J₁⟩, η₁⟩ hr₁ ⟨⟨⟨⟨σ₂, b₁₂⟩, b₂₂⟩, J₂⟩, η₂⟩ hr₂ hEq
      simp only [S₁, Aσ, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hr₁ hr₂
      rcases hr₁ with ⟨⟨⟨⟨⟨hσ₁, hσi₁⟩, _⟩, _⟩, hJ₁⟩, hη₁⟩
      rcases hr₂ with ⟨⟨⟨⟨⟨hσ₂, hσi₂⟩, _⟩, _⟩, hJ₂⟩, hη₂⟩
      simp only [Sigma.mk.inj_iff] at hEq
      rcases hEq with ⟨hηdEq, hIEq⟩
      simp only [heq_eq_eq] at hηdEq
      rcases hηdEq with ⟨hηEq, hb₂Eq⟩
      have hiJ₁ : i ∉ J₁ := fun h => (Finset.mem_erase.mp (hJ₁ h)).1 rfl
      have hiJ₂ : i ∉ J₂ := fun h => (Finset.mem_erase.mp (hJ₂ h)).1 rfl
      have hb₁Eq : b₁₁ = b₁₂ := by
        have := congrFun hηEq i; simpa [recolor] using this
      have hη'Eq : η₁ = η₂ := by
        ext v
        by_cases hv : v = i
        · subst hv
          rw [(mem_replaceSet_iff.mp hη₁).2 v hiJ₁, (mem_replaceSet_iff.mp hη₂).2 v hiJ₂,
            hσi₁, hσi₂]
        · have := congrFun hηEq v; simpa [recolor, hv] using this
      have hJ₁sub : J₁ ⊆ Uc F L c (recolor η₁ i b₁₁) := by
        intro u hu
        have huUc : u ∈ Uc F L c η₁ := subset_Uc_of_mem_replaceSet hσ₁ (hJ₁.trans (Finset.erase_subset _ _)) hη₁ hu
        have hne : u ≠ i := (Finset.mem_erase.mp (hJ₁ hu)).1
        have hnadj : ¬ F.Adj i u := fun hadj =>
          (mem_Ω_iff F L σ₁).mp hσ₁ |>.2 i u hadj (hσi₁.trans ((mem_Kc_iff c σ₁ u).mp (Finset.mem_of_mem_erase (hJ₁ hu))).symm)
        rw [mem_Uc_iff] at huUc ⊢
        rw [recolor_apply_ne _ hne, avail_recolor_nonadj L hnadj]
        exact huUc
      have hJ₂sub : J₂ ⊆ Uc F L c (recolor η₂ i b₁₂) := by
        intro u hu
        have huUc : u ∈ Uc F L c η₂ := subset_Uc_of_mem_replaceSet hσ₂ (hJ₂.trans (Finset.erase_subset _ _)) hη₂ hu
        have hne : u ≠ i := (Finset.mem_erase.mp (hJ₂ hu)).1
        have hnadj : ¬ F.Adj i u := fun hadj =>
          (mem_Ω_iff F L σ₂).mp hσ₂ |>.2 i u hadj (hσi₂.trans ((mem_Kc_iff c σ₂ u).mp (Finset.mem_of_mem_erase (hJ₂ hu))).symm)
        rw [mem_Uc_iff] at huUc ⊢
        rw [recolor_apply_ne _ hne, avail_recolor_nonadj L hnadj]
        exact huUc
      have hJEq : J₁ = J₂ := by
        subst hb₁Eq; subst hb₂Eq; subst hη'Eq
        have hI := eq_of_heq hIEq
        have := congrArg liftSet hI
        rwa [liftSet_pullSet hJ₁sub, liftSet_pullSet hJ₂sub] at this
      have hσEq : σ₁ = σ₂ := by
        rw [← restoreColor_of_mem_replaceSet (hJ₁.trans (Finset.erase_subset _ _)) hη₁,
          ← restoreColor_of_mem_replaceSet (hJ₂.trans (Finset.erase_subset _ _)) hη₂,
          hη'Eq, hJEq]
      subst hσEq; subst hb₁Eq; subst hb₂Eq; subst hJEq; subst hη'Eq; rfl
    · rintro ⟨⟨η, d⟩, I⟩ hq
      simp only [S₁, S₂, Aσ, Aη, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hq ⊢
      rcases hq with ⟨⟨⟨hη, hiUc⟩, hd⟩, hI, havoid⟩
      let iv : {v // v ∈ Uc F L c η} := ⟨i, hiUc⟩
      have hIubl := (avoidsClosedNbhd_iff_unblocked hiUc I).mp havoid
      have hinsI : insert iv I ∈ indepSets (F.induce (Uc F L c η : Set V)) :=
        indepSets_insert hI hIubl.2
      let η' := recolor η i c
      let σ := restoreColor c η' (liftSet I)
      have hσ_eq : σ = restoreColor c η (liftSet (insert iv I)) := by
        rw [liftSet_insert, restoreColor_insert]
        ext v
        by_cases hv : v = i
        · subst hv; simp [σ, η', iv, restoreColor, recolor]
        · by_cases hm : v ∈ liftSet I <;> simp [σ, η', iv, restoreColor, recolor, hv, hm]
      have hσΩ : σ ∈ Ω F L := by rw [hσ_eq]; exact restoreColor_mem_Ω hη hinsI
      have hσi : σ i = c := by rw [hσ_eq]; exact restoreColor_mem c η _ (by rw [liftSet_insert]; exact Finset.mem_insert_self _ _)
      have hav_σi : avail F L σ i = avail F L η i := by
        rw [hσ_eq]
        exact avail_restoreColor_eq hinsI
          (Finset.mem_union_right _ (by rw [liftSet_insert]; exact Finset.mem_insert_self _ _))
      have hKc_σ : Kc c σ = insert i (Kc c η ∪ liftSet I) := by
        rw [hσ_eq, Kc_restoreColor, liftSet_insert]
        ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hliftSub : liftSet I ⊆ (Kc c σ).erase i := by
        intro u hu
        rw [Finset.mem_erase, hKc_σ]
        exact ⟨fun hEq => havoid.1 (hEq ▸ hu), Finset.mem_insert_of_mem (Finset.mem_union_right _ hu)⟩
      refine ⟨⟨⟨⟨⟨σ, η i⟩, d⟩, liftSet I⟩, η'⟩, ?_, ?_⟩
      · refine ⟨⟨⟨⟨⟨hσΩ, hσi⟩, ?_⟩, ?_⟩, hliftSub⟩, ?_⟩
        · rw [hav_σi, Finset.mem_erase]
          exact ⟨((mem_Uc_iff F L c η i).mp hiUc).1, self_mem_avail hη i⟩
        · rw [hav_σi]; exact hd
        · rw [mem_replaceSet_iff]
          refine ⟨fun u hu => ?_, fun u hu => (restoreColor_notMem c η' (liftSet I) hu).symm⟩
          dsimp only at hu ⊢
          have hne : u ≠ i := fun hEq => havoid.1 (hEq ▸ hu)
          have huU : u ∈ Uc F L c η := liftSet_subset I hu
          dsimp only [η']
          rw [recolor_apply_ne _ hne, Finset.mem_erase]
          refine ⟨((mem_Uc_iff F L c η u).mp huU).1, ?_⟩
          have hav_σu : avail F L σ u = avail F L η u := by
            rw [hσ_eq]
            exact avail_restoreColor_eq hinsI
              (Finset.mem_union_right _ (by rw [liftSet_insert]; exact Finset.mem_insert_of_mem hu))
          rw [hav_σu]; exact self_mem_avail hη u
      · have hback : recolor η' i (η i) = η := by
          dsimp only [η']; rw [recolor_same, recolor_self]
        refine Sigma.ext (Sigma.ext hback (heq_of_eq rfl)) ?_
        rw [hback]
        exact heq_of_eq (pullSet_liftSet I)
    · rintro ⟨⟨⟨⟨σ, b₁⟩, b₂⟩, J'⟩, η'⟩ hr
      simp only [S₁, Aσ, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hr
      rcases hr with ⟨⟨⟨⟨⟨hσ, hσi⟩, hb₁⟩, hb₂⟩, hJ'⟩, hη'⟩
      have hJ'Kc : J' ⊆ Kc c σ := hJ'.trans (Finset.erase_subset i (Kc c σ))
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (hJ' h)).1 rfl
      let η := recolor η' i b₁
      have hcard_ηi : availCard F L η i = availCard F L σ i := by
        unfold availCard
        rw [avail_recolor_same, avail_of_mem_replaceSet hσ hJ'Kc hη' ((mem_Kc_iff c σ i).mpr hσi)]
      have hp_ηi : pInv F L η i = pInv F L σ i := by unfold pInv; rw [hcard_ηi]
      have hJ'subU : J' ⊆ Uc F L c η := by
        intro u hu
        have huUc : u ∈ Uc F L c η' := subset_Uc_of_mem_replaceSet hσ hJ'Kc hη' hu
        have hne : u ≠ i := (Finset.mem_erase.mp (hJ' hu)).1
        have hnadj : ¬ F.Adj i u := fun hadj =>
          (mem_Ω_iff F L σ).mp hσ |>.2 i u hadj (hσi.trans ((mem_Kc_iff c σ u).mp (hJ'Kc hu)).symm)
        rw [mem_Uc_iff] at huUc ⊢
        dsimp only [η]
        rw [recolor_apply_ne _ hne, avail_recolor_nonadj L hnadj]
        exact huUc
      have hKc_η : Kc c η = (Kc c σ).erase i \ J' := by
        have hb₁c : b₁ ≠ c := (Finset.mem_erase.mp hb₁).1
        ext u
        simp only [mem_Kc_iff, Finset.mem_sdiff, Finset.mem_erase]
        by_cases hui : u = i
        · subst hui; simp [η, recolor, hb₁c]
        · have := Finset.ext_iff.mp (Kc_of_mem_replaceSet hη') u
          simp only [mem_Kc_iff, Finset.mem_sdiff] at this
          simp [η, recolor, hui, this]
      have hwt :
          fwdProbOn F Δ L σ ((Kc c σ).erase i) J' =
            jointWeight F Δ L c η (pullSet (Uc F L c η) J') := by
        unfold fwdProbOn jointWeight kcFactor hcWeight
        rw [hKc_η]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hkKc : k ∈ Kc c σ := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hk).1
          have hnadj : ¬ F.Adj i k := fun hadj =>
            (mem_Ω_iff F L σ).mp hσ |>.2 i k hadj (hσi.trans ((mem_Kc_iff c σ k).mp hkKc).symm)
          have hav : availCard F L η k = availCard F L σ k := by
            unfold availCard
            rw [avail_recolor_nonadj L hnadj, avail_of_mem_replaceSet hσ hJ'Kc hη' hkKc]
          simp only [alphaProb, hav]
        · have hprod_map :
              ∏ u ∈ pullSet (Uc F L c η) J', fiberLam F Δ L c η u =
                ∏ k ∈ J', lamTilde F Δ L η k := by
            have h1 : ∏ k ∈ liftSet (pullSet (Uc F L c η) J'), lamTilde F Δ L η k =
                ∏ u ∈ pullSet (Uc F L c η) J', lamTilde F Δ L η u.1 := by
              unfold liftSet; rw [Finset.prod_map]; rfl
            rw [liftSet_pullSet hJ'subU] at h1
            exact h1.symm
          rw [hprod_map]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkKc : k ∈ Kc c σ := hJ'Kc hk
          have hnadj : ¬ F.Adj i k := fun hadj =>
            (mem_Ω_iff F L σ).mp hσ |>.2 i k hadj (hσi.trans ((mem_Kc_iff c σ k).mp hkKc).symm)
          have hav : availCard F L η k = availCard F L σ k := by
            unfold availCard
            rw [avail_recolor_nonadj L hnadj, avail_of_mem_replaceSet hσ hJ'Kc hη' hkKc]
          simp only [lamTilde, hav]
      have hrest1 : restoreColor c η (liftSet (pullSet (Uc F L c η) J')) = recolor σ i b₁ := by
        rw [liftSet_pullSet hJ'subU]
        ext v
        by_cases hv : v ∈ J'
        · have hne : v ≠ i := fun hEq => hiJ' (hEq ▸ hv)
          rw [restoreColor_mem c η J' hv, recolor_apply_ne _ hne]
          exact ((mem_Kc_iff c σ v).mp (hJ'Kc hv)).symm
        · rw [restoreColor_notMem c η J' hv]
          by_cases hvi : v = i
          · subst hvi; simp [η, recolor]
          · simp [η, recolor, hvi, (mem_replaceSet_iff.mp hη').2 v hv]
      have hrest2 :
          restoreColor c (recolor η i b₂) (liftSet (pullSet (Uc F L c η) J')) = recolor σ i b₂ := by
        rw [liftSet_pullSet hJ'subU]
        ext v
        by_cases hv : v ∈ J'
        · have hne : v ≠ i := fun hEq => hiJ' (hEq ▸ hv)
          rw [restoreColor_mem c _ J' hv, recolor_apply_ne _ hne]
          exact ((mem_Kc_iff c σ v).mp (hJ'Kc hv)).symm
        · rw [restoreColor_notMem c _ J' hv]
          by_cases hvi : v = i
          · subst hvi; simp [η, recolor]
          · simp [η, recolor, hvi, (mem_replaceSet_iff.mp hη').2 v hv]
      have hrec2 : recolor η i b₂ = recolor η' i b₂ := recolor_same η' i b₁ b₂
      rw [hcard_ηi, hp_ηi, hwt, hrest1, hrest2, hrec2]
  have hS1 :
      ∑ r ∈ S₁,
          (pInv F L r.1.1.1.1 i / (2 * ((availCard F L r.1.1.1.1 i : ℝ) - 1))) *
            fwdProbOn F Δ L r.1.1.1.1 ((Kc c r.1.1.1.1).erase i) r.1.2 *
            ((f (recolor r.1.1.1.1 i r.1.1.1.2) - fiberMean F Δ L c f (recolor r.2 i r.1.1.1.2)) -
              (f (recolor r.1.1.1.1 i r.1.1.2) - fiberMean F Δ L c f (recolor r.2 i r.1.1.2))) ^ 2 =
        ∑ σ ∈ Aσ, ∑ b₁ ∈ (avail F L σ i).erase c, ∑ b₂ ∈ ((avail F L σ i).erase c).erase b₁,
          ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
              fwdProbOn F Δ L σ ((Kc c σ).erase i) J' *
              ((f (recolor σ i b₁) - fiberMean F Δ L c f (recolor η' i b₁)) -
                (f (recolor σ i b₂) - fiberMean F Δ L c f (recolor η' i b₂))) ^ 2 := by
    dsimp only [S₁]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  have hS2 :
      ∑ q ∈ S₂,
          (pInv F L q.1.1 i / (2 * ((availCard F L q.1.1 i : ℝ) - 1))) *
            jointWeight F Δ L c q.1.1 q.2 *
            ((f (restoreColor c q.1.1 (liftSet q.2)) - fiberMean F Δ L c f q.1.1) -
              (f (restoreColor c (recolor q.1.1 i q.1.2) (liftSet q.2)) -
                fiberMean F Δ L c f (recolor q.1.1 i q.1.2))) ^ 2 =
        ∑ η ∈ Aη, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          ∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
              (fun I => avoidsClosedNbhd F i (liftSet I)),
            (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              jointWeight F Δ L c η I *
              ((f (restoreColor c η (liftSet I)) - fiberMean F Δ L c f η) -
                (f (restoreColor c (recolor η i d) (liftSet I)) -
                  fiberMean F Δ L c f (recolor η i d))) ^ 2 := by
    dsimp only [S₂]
    rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [← hS1, hbij, hS2]
  refine Finset.sum_le_sum fun η _ => Finset.sum_le_sum fun d _ => ?_
  have hdrop :
      ∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
          (fun I => avoidsClosedNbhd F i (liftSet I)),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            jointWeight F Δ L c η I *
            ((f (restoreColor c η (liftSet I)) - fiberMean F Δ L c f η) -
              (f (restoreColor c (recolor η i d) (liftSet I)) -
                fiberMean F Δ L c f (recolor η i d))) ^ 2 ≤
        ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            jointWeight F Δ L c η I *
            ((f (restoreColor c η (liftSet I)) - fiberMean F Δ L c f η) -
              (f (restoreColor c (recolor η i d) (liftSet I)) -
                fiberMean F Δ L c f (recolor η i d))) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ => ?_
    have ha1 := availCard_sub_one_pos hΔ hdeg hL η i
    exact mul_nonneg (mul_nonneg (div_nonneg (pInv_nonneg F L η i) (by linarith))
      (jointWeight_nonneg hΔ hdeg hL c η I)) (sq_nonneg _)
  refine hdrop.trans_eq ?_
  have hrew :
      ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            jointWeight F Δ L c η I *
            ((f (restoreColor c η (liftSet I)) - fiberMean F Δ L c f η) -
              (f (restoreColor c (recolor η i d) (liftSet I)) -
                fiberMean F Δ L c f (recolor η i d))) ^ 2 =
        bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
          hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
            (fun I =>
              ((f (restoreColor c η (liftSet I)) -
                  hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                    (fun J => f (restoreColor c η (liftSet J)))) -
                (f (restoreColor c (recolor η i d) (liftSet I)) -
                  fiberMean F Δ L c f (recolor η i d))) ^ 2) := by
    change ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)), _ =
      bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
        ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I * _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [jointWeight_eq_bgWeight_mul_hcProb hΔ hdeg hL]
    dsimp only [fiberMean]
    ring
  rw [hrew]
  congr 1
  exact hcE_sq_sub_mean_eq_var_add_sq _ (fiberLam_pos hΔ hdeg hL c η)
    (fun I => f (restoreColor c η (liftSet I)))
    (fun I => f (restoreColor c (recolor η i d) (liftSet I)))
    (fiberMean F Δ L c f (recolor η i d))

/-- **Step 4b (First term of eq. (4.4): variance term `Var_{ν_η}(g_η - g_{η'})`)**. -/
lemma step4_term1 {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    {L : V → Finset C} (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (f : (V → C) → ℝ) :
    (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
              (fun I => f (restoreColor c η (liftSet I)) -
                f (restoreColor c (recolor η i d) (liftSet I)))) / ((Ω F L).card : ℝ) ≤
      (4 * finInner (Ω F L) f (Lop F L f) + 11 * Theta F L f) / (thetaParam C_hc * (Δ : ℝ)) := by
  have hθpos : 0 < thetaParam C_hc := thetaParam_pos C_hc
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  -- Step 1: Apply `fiber_hc_gap` and expand `hcDirichlet` via deaths into `j.1 = i` and `j.1 ≠ i`.
  let diagSum (c : C) : ℝ :=
    ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
      jointWeight F Δ L c η I *
        ∑ i ∈ liftSet I, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η i) *
            (f (recolor (restoreColor c η (liftSet I)) i (η i)) -
              f (recolor (restoreColor c η (liftSet I)) i d)) ^ 2
  let offDiagSum (c : C) : ℝ :=
    ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
      jointWeight F Δ L c η I *
        ∑ u ∈ liftSet I, ∑ i ∈ (Uc F L c η) \ liftSet I,
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η u) *
              (mixedDiff f (restoreColor c η (liftSet I)) u i (η u) d) ^ 2
  have hsplit_c : ∀ c : C,
      ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) ≤
        (1 / thetaParam C_hc) * (diagSum c + offDiagSum c) := by
    intro c
    have hgap_step :
        ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
            ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                  (fun I => f (restoreColor c η (liftSet I)) -
                    f (restoreColor c (recolor η i d) (liftSet I))) ≤
          (1 / thetaParam C_hc) *
            ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
              ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                  hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                    (fun I => f (restoreColor c η (liftSet I)) -
                      f (restoreColor c (recolor η i d) (liftSet I))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      have hlam : ∀ u : {v // v ∈ Uc F L c η},
          0 < fiberLam F Δ L c η u ∧ fiberLam F Δ L c η u ≤ Λcap F Δ u.1 :=
        fun u => ⟨fiberLam_pos hΔ hdeg hL c η u, lamTilde_le_Λcap F Δ L η u.1⟩
      have hg := fiber_hc_gap F Δ (by omega) hdeg hpad (Uc F L c η) (fiberLam F Δ L c η) hlam
        (fun I => f (restoreColor c η (liftSet I)) - f (restoreColor c (recolor η i d) (liftSet I)))
      have hvar_le :
          hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
              (fun I => f (restoreColor c η (liftSet I)) -
                f (restoreColor c (recolor η i d) (liftSet I))) ≤
            (1 / thetaParam C_hc) *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hθpos]
        exact hg
      have ha1 := availCard_sub_one_pos hΔ hdeg hL η i
      have hcoeff_nn : 0 ≤ bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) :=
        mul_nonneg (bgWeight_nonneg hΔ hdeg hL c η) (div_nonneg (pInv_nonneg F L η i) (by linarith))
      calc
        _ ≤ (bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1)))) *
              ((1 / thetaParam C_hc) * hcDirichlet _ _ _) :=
            mul_le_mul_of_nonneg_left hvar_le hcoeff_nn
        _ = (1 / thetaParam C_hc) *
              (bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                hcDirichlet _ _ _) := by ring
    refine hgap_step.trans_eq ?_
    congr 1
    -- Expand `hcDirichlet` via deaths and split into diagonal (`j.1 = i`) and off-diagonal (`j.1 ≠ i`)
    have hdir_exp :
        ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
            ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                  (fun I => f (restoreColor c η (liftSet I)) -
                    f (restoreColor c (recolor η i d) (liftSet I))) =
          ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
            jointWeight F Δ L c η I *
              ∑ i ∈ Uc F L c η, ∑ u ∈ liftSet I, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η u) *
                  ((f (restoreColor c η (liftSet I)) -
                      f (restoreColor c (recolor η i d) (liftSet I))) -
                    (f (restoreColor c η ((liftSet I).erase u)) -
                      f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      have hfiltU :
          ∑ i : V,
              (if i ∈ Uc F L c η then
                ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                  bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                    hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                      (fun I => f (restoreColor c η (liftSet I)) -
                        f (restoreColor c (recolor η i d) (liftSet I)))
              else 0) =
            ∑ i ∈ Uc F L c η, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                jointWeight F Δ L c η I *
                  ∑ u ∈ liftSet I,
                    (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                      (1 - birthTilde F Δ L η u) *
                      ((f (restoreColor c η (liftSet I)) -
                          f (restoreColor c (recolor η i d) (liftSet I))) -
                        (f (restoreColor c η ((liftSet I).erase u)) -
                          f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2 := by
        rw [← Finset.sum_filter]
        have hU : Finset.univ.filter (fun i => i ∈ Uc F L c η) = Uc F L c η := by ext i; simp
        rw [hU]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
        calc
          bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I)))
              = ∑ u : {v // v ∈ Uc F L c η},
                  ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                    if u ∈ I then
                      jointWeight F Δ L c η I *
                        ((pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                          (1 - birthTilde F Δ L η u.1) *
                          ((f (restoreColor c η (liftSet I)) -
                              f (restoreColor c (recolor η i d) (liftSet I))) -
                            (f (restoreColor c η ((liftSet I).erase u.1)) -
                              f (restoreColor c (recolor η i d) ((liftSet I).erase u.1)))) ^ 2)
                    else 0 := by
                unfold hcDirichlet
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [hcSiteEnergy_eq_death _ (fiberLam_pos hΔ hdeg hL c η) u, Finset.mul_sum,
                  Finset.sum_filter]
                refine Finset.sum_congr rfl fun I _ => ?_
                split_ifs with hu
                · rw [liftSet_erase]
                  have hjw := jointWeight_eq_bgWeight_mul_hcProb hΔ hdeg hL c η I
                  change bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                      (hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η) I *
                        (1 - birthTilde F Δ L η u.1) * _) = _
                  rw [hjw]; ring
                · simp
          _ = ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                jointWeight F Δ L c η I *
                  ∑ u ∈ liftSet I,
                    (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                      (1 - birthTilde F Δ L η u) *
                      ((f (restoreColor c η (liftSet I)) -
                          f (restoreColor c (recolor η i d) (liftSet I))) -
                        (f (restoreColor c η ((liftSet I).erase u)) -
                          f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [← Finset.sum_filter]
                have hfilt : Finset.univ.filter (fun u : {v // v ∈ Uc F L c η} => u ∈ I) = I := by
                  ext u; simp
                rw [hfilt, Finset.mul_sum]
                unfold liftSet
                rw [Finset.sum_map]
                rfl
      rw [hfiltU]
      -- Swap `(i, d)` inside `I`
      simp_rw [Finset.sum_comm (s := ((avail F L η _).erase c).erase (η _))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hdir_exp]
    dsimp only [diagSum, offDiagSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← mul_add]
    congr 1
    -- Split `i ∈ Uc F L c η` into `i ∈ liftSet I` and `i ∈ (Uc F L c η) \ liftSet I`
    have hsplitU :
        ∑ i ∈ Uc F L c η, ∑ u ∈ liftSet I, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η u) *
              ((f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) -
                (f (restoreColor c η ((liftSet I).erase u)) -
                  f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2 =
          (∑ i ∈ liftSet I, ∑ u ∈ liftSet I, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η u) *
              ((f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) -
                (f (restoreColor c η ((liftSet I).erase u)) -
                  f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2) +
          (∑ i ∈ (Uc F L c η) \ liftSet I, ∑ u ∈ liftSet I,
            ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η u) *
                ((f (restoreColor c η (liftSet I)) -
                    f (restoreColor c (recolor η i d) (liftSet I))) -
                  (f (restoreColor c η ((liftSet I).erase u)) -
                    f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      exact Finset.sum_congr (Finset.union_sdiff_of_subset (liftSet_subset I)).symm fun _ _ => rfl
    rw [hsplitU]
    congr 1
    · -- Case `i ∈ liftSet I`: only `u = i` is nonzero!
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase _ _ hi]
      have hrest0 :
          ∑ u ∈ (liftSet I).erase i, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η u) *
                ((f (restoreColor c η (liftSet I)) -
                    f (restoreColor c (recolor η i d) (liftSet I))) -
                  (f (restoreColor c η ((liftSet I).erase u)) -
                    f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun d _ => ?_
        have hui : u ≠ i := (Finset.mem_erase.mp hu).1
        have heq1 : restoreColor c (recolor η i d) (liftSet I) = restoreColor c η (liftSet I) := by
          ext v
          by_cases hv : v = i
          · subst hv; simp [restoreColor, hi]
          · by_cases hm : v ∈ liftSet I <;> simp [restoreColor, recolor, hv, hm]
        have heq2 : restoreColor c (recolor η i d) ((liftSet I).erase u) =
            restoreColor c η ((liftSet I).erase u) := by
          have hi_er : i ∈ (liftSet I).erase u := Finset.mem_erase.mpr ⟨hui.symm, hi⟩
          ext v
          by_cases hv : v = i
          · subst hv; simp [restoreColor, hi_er]
          · by_cases hm : v ∈ (liftSet I).erase u <;> simp [restoreColor, recolor, hv, hm]
        rw [heq1, heq2]; ring
      rw [hrest0, add_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      have heq1 : restoreColor c (recolor η i d) (liftSet I) = restoreColor c η (liftSet I) := by
        ext v
        by_cases hv : v = i
        · subst hv; simp [restoreColor, hi]
        · by_cases hm : v ∈ liftSet I <;> simp [restoreColor, recolor, hv, hm]
      have heq2 : restoreColor c η ((liftSet I).erase i) =
          recolor (restoreColor c η (liftSet I)) i (η i) := restoreColor_erase c η (liftSet I) i
      have heq3 : restoreColor c (recolor η i d) ((liftSet I).erase i) =
          recolor (restoreColor c η (liftSet I)) i d := by
        rw [restoreColor_erase, recolor_apply_self, heq1]
      rw [heq1, heq2, heq3]
      ring
    · -- Case `i ∈ (Uc F L c η) \ liftSet I`: equals `mixedDiff`!
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun i hi => ?_
      have hi_not : i ∉ liftSet I := (Finset.mem_sdiff.mp hi).2
      have hui : u ≠ i := fun hEq => hi_not (hEq ▸ hu)
      refine Finset.sum_congr rfl fun d _ => ?_
      set σ := restoreColor c η (liftSet I)
      have heq1 : restoreColor c (recolor η i d) (liftSet I) = recolor σ i d := by
        ext v
        by_cases hv : v = i
        · subst hv; simp [σ, restoreColor, recolor, hi_not]
        · by_cases hm : v ∈ liftSet I <;> simp [σ, restoreColor, recolor, hv, hm]
      have heq2 : restoreColor c η ((liftSet I).erase u) = recolor σ u (η u) :=
        restoreColor_erase c η (liftSet I) u
      have heq3 : restoreColor c (recolor η i d) ((liftSet I).erase u) =
          recolor (recolor σ u (η u)) i d := by
        ext v
        by_cases hvi : v = i
        · subst hvi
          have hnot : v ∉ (liftSet I).erase u := fun h => hi_not (Finset.mem_of_mem_erase h)
          simp [restoreColor, recolor, hnot]
        · by_cases hvu : v = u
          · subst hvu; simp [restoreColor, recolor, hvi]
          · by_cases hm : v ∈ liftSet I <;> simp [σ, restoreColor, recolor, hvi, hvu, hm]
      rw [heq1, heq2, heq3]
      unfold mixedDiff
      ring
  -- Bound 1: Diagonal sum `∑_c diagSum c / |Ω| ≤ (4 / Δ) * D`
  have hdiag_bound :
      (∑ c ∈ colorUniv L, diagSum c) / ((Ω F L).card : ℝ) ≤
        (4 / (Δ : ℝ)) * finInner (Ω F L) f (Lop F L f) := by
    have hdiag_c : ∀ c : C, diagSum c / ((Ω F L).card : ℝ) ≤ (4 / (Δ : ℝ)) * Vc F L c f f := by
      intro c
      have hfwd := sum_joint_eq_sum_fwd F Δ L c (fun σ J η =>
        ∑ i ∈ J, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η i) *
            (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2)
      have hdiag_le :
          diagSum c ≤
            (4 / (Δ : ℝ)) *
              ∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, (1 - pInv F L σ i) * CovMinusC F L i c f f σ := by
        dsimp only [diagSum]
        rw [hfwd, Finset.mul_sum]
        refine Finset.sum_le_sum fun σ hσ => ?_
        -- Swap `i ∈ J` outside `(J, η)`
        have hswap :
            ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                fwdProb F Δ L c σ J *
                  ∑ i ∈ J, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                    (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                      (1 - birthTilde F Δ L η i) *
                      (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2 =
              ∑ i ∈ Kc c σ, ∑ b₁ ∈ (avail F L σ i).erase c,
                ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                  lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) *
                    (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                    (f (recolor σ i b₁) - f (recolor σ i d)) ^ 2 := by
          have h1 :
              ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                  fwdProb F Δ L c σ J *
                    ∑ i ∈ J, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                      (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                        (1 - birthTilde F Δ L η i) *
                        (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2 =
                ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                  ∑ i ∈ Kc c σ,
                    if i ∈ J then
                      fwdProb F Δ L c σ J *
                        ∑ d ∈ ((avail F L σ i).erase c).erase (η i),
                          (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                            (1 - birthTilde F Δ L σ i) *
                            (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2
                    else 0 := by
            refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun η hη => ?_
            have hJsub : J ⊆ Kc c σ := Finset.mem_powerset.mp hJ
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hfilt : (Kc c σ).filter (fun i => i ∈ J) = J := by
              ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hJsub h, h⟩⟩
            rw [hfilt]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hav := avail_of_mem_replaceSet hσ hJsub hη (hJsub hi)
            have hcard : availCard F L η i = availCard F L σ i := by unfold availCard; rw [hav]
            have hp : pInv F L η i = pInv F L σ i := by unfold pInv; rw [hcard]
            have hbt : birthTilde F Δ L η i = birthTilde F Δ L σ i := by
              simp only [birthTilde, lamTilde, hcard]
            rw [hav, hcard, hp, hbt]
          rw [h1]
          simp_rw [Finset.sum_comm (s := replaceSet F L c σ _)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [sum_powerset_split (Kc c σ) hi]
          have hzero :
              ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η ∈ replaceSet F L c σ J',
                (if i ∈ J' then
                  fwdProb F Δ L c σ J' *
                    ∑ d ∈ ((avail F L σ i).erase c).erase (η i),
                      (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                        (1 - birthTilde F Δ L σ i) *
                        (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun J' hJ' => Finset.sum_eq_zero fun _ _ => ?_
            have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
            simp [hiJ']
          rw [hzero, zero_add]
          have hfact :
              ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
                  (if i ∈ insert i J' then
                    fwdProb F Δ L c σ (insert i J') *
                      ∑ d ∈ ((avail F L σ i).erase c).erase (η i),
                        (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                          (1 - birthTilde F Δ L σ i) *
                          (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2
                  else 0) =
                ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ b₁ ∈ (avail F L σ i).erase c,
                  ∑ _η' ∈ replaceSet F L c σ J',
                    fwdProbOn F Δ L σ ((Kc c σ).erase i) J' *
                      ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                        lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) *
                          (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                          (f (recolor σ i b₁) - f (recolor σ i d)) ^ 2 := by
            refine Finset.sum_congr rfl fun J' hJ' => ?_
            have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
            rw [sum_replaceSet_insert hi hiJ']
            refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun η' _ => ?_
            simp only [Finset.mem_insert_self, ↓reduceIte, recolor_apply_self]
            unfold fwdProb
            rw [fwdProbOn_insert L σ hiJ', Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
          rw [hfact, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          have hpull :
              ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ _η' ∈ replaceSet F L c σ J',
                  fwdProbOn F Δ L σ ((Kc c σ).erase i) J' *
                    ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                      lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) *
                        (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                        (f (recolor σ i b₁) - f (recolor σ i d)) ^ 2 =
                (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ _η' ∈ replaceSet F L c σ J',
                  fwdProbOn F Δ L σ ((Kc c σ).erase i) J') *
                  ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                    lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) *
                      (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                      (f (recolor σ i b₁) - f (recolor σ i d)) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun J' _ => (Finset.sum_mul _ _ _).symm
          rw [hpull, sum_fwdProbOn_eq_one hΔ hdeg hL hσ (Finset.erase_subset i (Kc c σ)), one_mul]
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hσi : σ i = c := (mem_Kc_iff c σ i).mp hi
        have ha1_pos := availCard_sub_one_pos hΔ hdeg hL σ i
        have ha_pos : (0 : ℝ) < (availCard F L σ i : ℝ) := by linarith
        have hmemc : c ∈ avail F L σ i := hσi ▸ self_mem_avail hσ i
        have hcard_erase : (((avail F L σ i).erase c).card : ℝ) = (availCard F L σ i : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hmemc]
          have hpos : 1 ≤ availCard F L σ i := availCard_pos hσ i
          change ((availCard F L σ i - 1 : ℕ) : ℝ) = (availCard F L σ i : ℝ) - 1
          rw [Nat.cast_sub hpos, Nat.cast_one]
        have hAne : ((avail F L σ i).erase c).Nonempty := by
          rw [← Finset.card_pos]
          have : (0 : ℝ) < (((avail F L σ i).erase c).card : ℝ) := by linarith
          exact_mod_cast this
        have hcov :
            (4 / (Δ : ℝ)) * ((1 - pInv F L σ i) * CovMinusC F L i c f f σ) =
              ∑ b₁ ∈ (avail F L σ i).erase c, ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                ((4 / (Δ : ℝ)) * (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1)))) *
                  (f (recolor σ i b₁) - f (recolor σ i d)) ^ 2 := by
          unfold CovMinusC EvMinusC
          rw [if_pos hσi, if_pos hσi]
          have hsq :
              ∑ b ∈ (avail F L σ i).erase c,
                  (f (recolor σ i b) -
                    (∑ b' ∈ (avail F L σ i).erase c, f (recolor σ i b')) /
                      ((availCard F L σ i : ℝ) - 1)) *
                  (f (recolor σ i b) -
                    (∑ b' ∈ (avail F L σ i).erase c, f (recolor σ i b')) /
                      ((availCard F L σ i : ℝ) - 1)) =
                ∑ b ∈ (avail F L σ i).erase c,
                  (f (recolor σ i b) -
                    (∑ b' ∈ (avail F L σ i).erase c, f (recolor σ i b')) /
                      (((avail F L σ i).erase c).card : ℝ)) ^ 2 := by
            rw [hcard_erase]
            refine Finset.sum_congr rfl fun b _ => (sq _).symm
          rw [hsq, ← hcard_erase, sum_sq_sub_avg_eq_half_pair _ hAne (fun b => f (recolor σ i b)),
            hcard_erase]
          have hp_rel :
              (1 - pInv F L σ i) / (2 * ((availCard F L σ i : ℝ) - 1) ^ 2) =
                pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1)) := by
            unfold pInv
            field_simp [ha_pos.ne', ha1_pos.ne']
          rw [mul_div_assoc', ← div_mul_eq_mul_div, hp_rel, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.mul_sum _ _ _
        rw [hcov]
        refine Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun d _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 := lamTilde_mul_one_sub_birthTilde_le_pInv hΔ hdeg hL σ i
        have h2 := pInv_le_four_div_Delta hΔ hdeg hL σ i
        have hp_nn := pInv_nonneg F L σ i
        have hbt_le : 0 ≤ 1 - birthTilde F Δ L σ i := by
          unfold birthTilde
          have hlp := lamTilde_pos hΔ hdeg hL σ i
          rw [sub_nonneg, div_le_one (by linarith)]
          linarith
        have hlt_nn : 0 ≤ lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) :=
          mul_nonneg (lamTilde_pos hΔ hdeg hL σ i).le hbt_le
        calc
          lamTilde F Δ L σ i * (1 - birthTilde F Δ L σ i) *
              (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1)))
              ≤ pInv F L σ i * (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_right h1 (div_nonneg hp_nn (by linarith))
          _ ≤ (4 / (Δ : ℝ)) * (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_right h2 (div_nonneg hp_nn (by linarith))
      have hVc_eq :
          Vc F L c f f =
            (∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, (1 - pInv F L σ i) * CovMinusC F L i c f f σ) /
              ((Ω F L).card : ℝ) := by
        unfold Vc finE
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_filter]
        rfl
      rw [hVc_eq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hdiag_le (Nat.cast_nonneg _)
    calc
      (∑ c ∈ colorUniv L, diagSum c) / ((Ω F L).card : ℝ)
          = ∑ c ∈ colorUniv L, diagSum c / ((Ω F L).card : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ c ∈ colorUniv L, (4 / (Δ : ℝ)) * Vc F L c f f :=
            Finset.sum_le_sum fun c _ => hdiag_c c
      _ = (4 / (Δ : ℝ)) * ∑ c ∈ colorUniv L, Vc F L c f f := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 / (Δ : ℝ)) * finInner (Ω F L) f (Lop F L f) :=
            mul_le_mul_of_nonneg_left (sum_Vc_le_D F L f) (by positivity)
  -- Bound 2: Off-diagonal sum `∑_c offDiagSum c / |Ω| ≤ (11 / Δ) * Theta F L f`
  have hoff_bound :
      (∑ c ∈ colorUniv L, offDiagSum c) / ((Ω F L).card : ℝ) ≤
        (11 / (Δ : ℝ)) * Theta F L f := by
    have hoff_c : ∀ c : C,
        offDiagSum c ≤
          (11 / (Δ : ℝ)) *
            ∑ σ ∈ Ω F L, ∑ u ∈ Kc c σ, ∑ b_u ∈ (avail F L σ u).erase (σ u),
              ∑ i ∈ Finset.univ.erase u, ∑ d ∈ (avail F L σ i).erase (σ i),
                if recolor (recolor σ u b_u) i d ∈ Ω F L then
                  pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                else 0 := by
      intro c
      -- First upper bound the inner `(i, d)` sum pointwise on `(η, I)` by the full legal-rectangle sum
      have hpt_off :
          offDiagSum c ≤
            ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
              jointWeight F Δ L c η I *
                ∑ u ∈ liftSet I, (1 - birthTilde F Δ L η u) *
                  ∑ i ∈ Finset.univ.erase u,
                    ∑ d ∈ (avail F L (restoreColor c η (liftSet I)) i).erase
                        (restoreColor c η (liftSet I) i),
                      if recolor (recolor (restoreColor c η (liftSet I)) u (η u)) i d ∈ Ω F L then
                        (11 / (Δ : ℝ)) * pInv F L (restoreColor c η (liftSet I)) i *
                          (mixedDiff f (restoreColor c η (liftSet I)) u i (η u) d) ^ 2
                      else 0 := by
        dsimp only [offDiagSum]
        refine Finset.sum_le_sum fun η hη => Finset.sum_le_sum fun I hI => ?_
        refine mul_le_mul_of_nonneg_left ?_ (jointWeight_nonneg hΔ hdeg hL c η I)
        set σ := restoreColor c η (liftSet I)
        have hσΩ : σ ∈ Ω F L := restoreColor_mem_Ω hη hI
        refine Finset.sum_le_sum fun u hu => ?_
        have hbt_nn : 0 ≤ 1 - birthTilde F Δ L η u := by
          unfold birthTilde
          have hlp := lamTilde_pos hΔ hdeg hL η u
          rw [sub_nonneg, div_le_one (by linarith)]
          linarith
        have hsub_i : (Uc F L c η) \ liftSet I ⊆ Finset.univ.erase u := by
          intro i hi
          rw [Finset.mem_erase]
          refine ⟨fun hEq => (Finset.mem_sdiff.mp hi).2 (hEq ▸ hu), Finset.mem_univ i⟩
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun i hi => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_i fun i _ _ =>
            mul_nonneg hbt_nn (Finset.sum_nonneg fun d _ => by
              split_ifs
              · exact mul_nonneg (mul_nonneg (by positivity) (pInv_nonneg F L σ i)) (sq_nonneg _)
              · exact le_rfl))
        have hiU : i ∈ Uc F L c η := (Finset.mem_sdiff.mp hi).1
        have hi_not : i ∉ liftSet I := (Finset.mem_sdiff.mp hi).2
        have hσi : σ i = η i := restoreColor_notMem c η (liftSet I) hi_not
        have hsub_d : ((avail F L η i).erase c).erase (η i) ⊆ (avail F L σ i).erase (σ i) := by
          intro d hd
          rw [Finset.mem_erase] at hd ⊢
          have hd_er := Finset.mem_erase.mp hd.2
          refine ⟨by rw [hσi]; exact hd.1, ?_⟩
          have hd_av := hd_er.2
          rw [avail, Finset.mem_filter] at hd_av ⊢
          refine ⟨hd_av.1, fun w hiw => ?_⟩
          dsimp only [σ]
          by_cases hw : w ∈ liftSet I
          · rw [restoreColor_mem c η (liftSet I) hw]; exact hd_er.1.symm
          · rw [restoreColor_notMem c η (liftSet I) hw]; exact hd_av.2 w hiw
        have hcoeff_le :
            pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1)) ≤
              (11 / (Δ : ℝ)) * pInv F L σ i := by
          have h5 := pInv_le_five_mul_pInv hdeg hL hσΩ hη i
          have ha1 := availCard_sub_one_pos hΔ hdeg hL η i
          have ha_lo : (Δ : ℝ) / 4 - 1 ≤ (availCard F L η i : ℝ) - 1 := by
            linarith [availCard_ge_quarter_Delta hdeg hL η i]
          have hΔ100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          have h5_2 : 5 / (2 * ((availCard F L η i : ℝ) - 1)) ≤ 11 / (Δ : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) hΔpos]
            linarith
          calc
            pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))
                ≤ (5 * pInv F L σ i) / (2 * ((availCard F L η i : ℝ) - 1)) :=
                  div_le_div_of_nonneg_right h5 (by linarith)
            _ = (5 / (2 * ((availCard F L η i : ℝ) - 1))) * pInv F L σ i := by ring
            _ ≤ (11 / (Δ : ℝ)) * pInv F L σ i :=
                  mul_le_mul_of_nonneg_right h5_2 (pInv_nonneg F L σ i)
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun d hd => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun d _ _ => by
            split_ifs
            · exact mul_nonneg hbt_nn
                (mul_nonneg (mul_nonneg (by positivity) (pInv_nonneg F L σ i)) (sq_nonneg _))
            · exact mul_nonneg hbt_nn le_rfl)
        -- Show `recolor (recolor σ u (η u)) i d ∈ Ω F L`
        have hlegal : recolor (recolor σ u (η u)) i d ∈ Ω F L := by
          have hd_av : d ∈ avail F L η i :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
          have hη'Ω : recolor η i d ∈ Ω F L := recolor_mem_Ω hη hd_av
          have hUc_eq : Uc F L c (recolor η i d) = Uc F L c η :=
            (Kc_Uc_kcFactor_recolor_ne_c (Δ := Δ) hiU (Finset.mem_of_mem_erase hd)).2.1
          rcases (mem_liftSet_iff I u).mp hu with ⟨huU, huI⟩
          have hI_er : I.erase ⟨u, huU⟩ ∈ indepSets (F.induce (Uc F L c η : Set V)) :=
            indepSets_erase hI ⟨u, huU⟩
          have hI_er' :
              pullSet (Uc F L c (recolor η i d)) (liftSet (I.erase ⟨u, huU⟩)) ∈
                indepSets (F.induce (Uc F L c (recolor η i d) : Set V)) := by
            rw [mem_indepSets_iff] at hI_er ⊢
            intro a ha b hb hadj
            have ha' : a.1 ∈ liftSet (I.erase ⟨u, huU⟩) := (Finset.mem_filter.mp ha).2
            have hb' : b.1 ∈ liftSet (I.erase ⟨u, huU⟩) := (Finset.mem_filter.mp hb).2
            rcases (mem_liftSet_iff _ a.1).mp ha' with ⟨haU, haI⟩
            rcases (mem_liftSet_iff _ b.1).mp hb' with ⟨hbU, hbI⟩
            exact hI_er ⟨a.1, haU⟩ haI ⟨b.1, hbU⟩ hbI hadj
          have hmemΩ := restoreColor_mem_Ω hη'Ω hI_er'
          have hsub' : liftSet (I.erase ⟨u, huU⟩) ⊆ Uc F L c (recolor η i d) := by
            rw [hUc_eq]; exact liftSet_subset _
          rw [liftSet_pullSet hsub', liftSet_erase] at hmemΩ
          have heq_rec : restoreColor c (recolor η i d) ((liftSet I).erase u) =
              recolor (recolor σ u (η u)) i d := by
            ext v
            by_cases hvi : v = i
            · subst hvi
              have hnot : v ∉ (liftSet I).erase u := fun h => hi_not (Finset.mem_of_mem_erase h)
              simp [restoreColor, recolor, hnot]
            · by_cases hvu : v = u
              · subst hvu; simp [restoreColor, recolor, hvi]
              · by_cases hm : v ∈ liftSet I <;> simp [σ, restoreColor, recolor, hvi, hvu, hm]
          rwa [heq_rec] at hmemΩ
        rw [if_pos hlegal]
        calc
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Δ L η u) *
              (mixedDiff f σ u i (η u) d) ^ 2
              = (1 - birthTilde F Δ L η u) *
                  ((pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                    (mixedDiff f σ u i (η u) d) ^ 2) := by ring
          _ ≤ (1 - birthTilde F Δ L η u) *
                (((11 / (Δ : ℝ)) * pInv F L σ i) * (mixedDiff f σ u i (η u) d) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)) hbt_nn
          _ = (1 - birthTilde F Δ L η u) *
                ((11 / (Δ : ℝ)) * pInv F L σ i * (mixedDiff f σ u i (η u) d) ^ 2) := by ring
      refine hpt_off.trans ?_
      -- Reindex via `sum_joint_eq_sum_fwd` and marginalize out `(J \ {u}, η_{-u})`
      let innerRect (σ : V → C) (u : V) (b_u : C) : ℝ :=
        ∑ i ∈ Finset.univ.erase u, ∑ d ∈ (avail F L σ i).erase (σ i),
          if recolor (recolor σ u b_u) i d ∈ Ω F L then
            (11 / (Δ : ℝ)) * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
          else 0
      have hfwd := sum_joint_eq_sum_fwd F Δ L c (fun σ J η =>
        ∑ u ∈ J, (1 - birthTilde F Δ L η u) * innerRect σ u (η u))
      change _ ≤ _
      rw [hfwd, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ hσ => ?_
      have hswap :
          ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
              fwdProb F Δ L c σ J *
                ∑ u ∈ J, (1 - birthTilde F Δ L η u) * innerRect σ u (η u) =
            ∑ u ∈ Kc c σ, ∑ b_u ∈ (avail F L σ u).erase c,
              lamTilde F Δ L σ u * (1 - birthTilde F Δ L σ u) * innerRect σ u b_u := by
        have h1 :
            ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                fwdProb F Δ L c σ J *
                  ∑ u ∈ J, (1 - birthTilde F Δ L η u) * innerRect σ u (η u) =
              ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                ∑ u ∈ Kc c σ,
                  if u ∈ J then
                    fwdProb F Δ L c σ J * (1 - birthTilde F Δ L σ u) * innerRect σ u (η u)
                  else 0 := by
          refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun η hη => ?_
          have hJsub : J ⊆ Kc c σ := Finset.mem_powerset.mp hJ
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hfilt : (Kc c σ).filter (fun u => u ∈ J) = J := by
            ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hJsub h, h⟩⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hav : availCard F L η u = availCard F L σ u := by
            unfold availCard; rw [avail_of_mem_replaceSet hσ hJsub hη (hJsub hu)]
          have hbt : birthTilde F Δ L η u = birthTilde F Δ L σ u := by
            simp only [birthTilde, lamTilde, hav]
          rw [hbt]; ring
        rw [h1]
        simp_rw [Finset.sum_comm (s := replaceSet F L c σ _)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [sum_powerset_split (Kc c σ) hu]
        have hzero :
            ∑ J' ∈ ((Kc c σ).erase u).powerset, ∑ η ∈ replaceSet F L c σ J',
              (if u ∈ J' then
                fwdProb F Δ L c σ J' * (1 - birthTilde F Δ L σ u) * innerRect σ u (η u)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun J' hJ' => Finset.sum_eq_zero fun _ _ => ?_
          have huJ' : u ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
          simp [huJ']
        rw [hzero, zero_add]
        have hfact :
            ∑ J' ∈ ((Kc c σ).erase u).powerset, ∑ η ∈ replaceSet F L c σ (insert u J'),
                (if u ∈ insert u J' then
                  fwdProb F Δ L c σ (insert u J') * (1 - birthTilde F Δ L σ u) * innerRect σ u (η u)
                else 0) =
              ∑ J' ∈ ((Kc c σ).erase u).powerset, ∑ b_u ∈ (avail F L σ u).erase c,
                ∑ _η' ∈ replaceSet F L c σ J',
                  fwdProbOn F Δ L σ ((Kc c σ).erase u) J' *
                    (lamTilde F Δ L σ u * (1 - birthTilde F Δ L σ u) * innerRect σ u b_u) := by
          refine Finset.sum_congr rfl fun J' hJ' => ?_
          have huJ' : u ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
          rw [sum_replaceSet_insert hu huJ']
          refine Finset.sum_congr rfl fun b_u _ => Finset.sum_congr rfl fun η' _ => ?_
          simp only [Finset.mem_insert_self, ↓reduceIte, recolor_apply_self]
          unfold fwdProb
          rw [fwdProbOn_insert L σ huJ']
          ring
        rw [hfact, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b_u _ => ?_
        have hpull :
            ∑ J' ∈ ((Kc c σ).erase u).powerset, ∑ _η' ∈ replaceSet F L c σ J',
                fwdProbOn F Δ L σ ((Kc c σ).erase u) J' *
                  (lamTilde F Δ L σ u * (1 - birthTilde F Δ L σ u) * innerRect σ u b_u) =
              (∑ J' ∈ ((Kc c σ).erase u).powerset, ∑ _η' ∈ replaceSet F L c σ J',
                fwdProbOn F Δ L σ ((Kc c σ).erase u) J') *
                (lamTilde F Δ L σ u * (1 - birthTilde F Δ L σ u) * innerRect σ u b_u) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun J' _ => (Finset.sum_mul _ _ _).symm
        rw [hpull, sum_fwdProbOn_eq_one hΔ hdeg hL hσ (Finset.erase_subset u (Kc c σ)), one_mul]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hσu : σ u = c := (mem_Kc_iff c σ u).mp hu
      rw [hσu, Finset.mul_sum]
      refine Finset.sum_le_sum fun b_u _ => ?_
      have hinner_nn : 0 ≤ innerRect σ u b_u :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun d _ => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (by positivity) (pInv_nonneg F L σ i)) (sq_nonneg _)
          · exact le_rfl
      calc
        lamTilde F Δ L σ u * (1 - birthTilde F Δ L σ u) * innerRect σ u b_u
            ≤ pInv F L σ u * innerRect σ u b_u :=
              mul_le_mul_of_nonneg_right
                (lamTilde_mul_one_sub_birthTilde_le_pInv hΔ hdeg hL σ u) hinner_nn
        _ = (11 / (Δ : ℝ)) *
              ∑ i ∈ Finset.univ.erase u, ∑ d ∈ (avail F L σ i).erase (σ i),
                if recolor (recolor σ u b_u) i d ∈ Ω F L then
                  pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                else 0 := by
              dsimp only [innerRect]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    have hsum_c :
        ∑ c ∈ colorUniv L, offDiagSum c ≤
          (11 / (Δ : ℝ)) *
            ∑ u : V, ∑ i ∈ Finset.univ.erase u, ∑ σ ∈ Ω F L,
              ∑ b_u ∈ (avail F L σ u).erase (σ u), ∑ d ∈ (avail F L σ i).erase (σ i),
                if recolor (recolor σ u b_u) i d ∈ Ω F L then
                  pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                else 0 := by
      calc
        ∑ c ∈ colorUniv L, offDiagSum c
            ≤ ∑ c ∈ colorUniv L, (11 / (Δ : ℝ)) *
                ∑ σ ∈ Ω F L, ∑ u ∈ Kc c σ, ∑ b_u ∈ (avail F L σ u).erase (σ u),
                  ∑ i ∈ Finset.univ.erase u, ∑ d ∈ (avail F L σ i).erase (σ i),
                    if recolor (recolor σ u b_u) i d ∈ Ω F L then
                      pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                    else 0 := Finset.sum_le_sum fun c _ => hoff_c c
        _ = (11 / (Δ : ℝ)) *
              ∑ c ∈ colorUniv L, ∑ σ ∈ Ω F L, ∑ u : V,
                if σ u = c then
                  ∑ b_u ∈ (avail F L σ u).erase (σ u),
                    ∑ i ∈ Finset.univ.erase u, ∑ d ∈ (avail F L σ i).erase (σ i),
                      if recolor (recolor σ u b_u) i d ∈ Ω F L then
                        pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                      else 0
                else 0 := by
              rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun σ _ => ?_
              rw [← Finset.sum_filter]; rfl
        _ = (11 / (Δ : ℝ)) *
              ∑ σ ∈ Ω F L, ∑ u : V,
                ∑ b_u ∈ (avail F L σ u).erase (σ u),
                  ∑ i ∈ Finset.univ.erase u, ∑ d ∈ (avail F L σ i).erase (σ i),
                    if recolor (recolor σ u b_u) i d ∈ Ω F L then
                      pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                    else 0 := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ hσ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_ite_eq (colorUniv L) (σ u), if_pos (mem_colorUniv_of_mem_Ω hσ u)]
        _ = (11 / (Δ : ℝ)) *
              ∑ u : V, ∑ i ∈ Finset.univ.erase u, ∑ σ ∈ Ω F L,
                ∑ b_u ∈ (avail F L σ u).erase (σ u), ∑ d ∈ (avail F L σ i).erase (σ i),
                  if recolor (recolor σ u b_u) i d ∈ Ω F L then
                    pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                  else 0 := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              simp_rw [Finset.sum_comm (s := (avail F L _ u).erase _)]
              rw [Finset.sum_comm]
    have hTheta_eq :
        Theta F L f =
          (∑ u : V, ∑ i ∈ Finset.univ.erase u, ∑ σ ∈ Ω F L,
            ∑ b_u ∈ (avail F L σ u).erase (σ u), ∑ d ∈ (avail F L σ i).erase (σ i),
              if recolor (recolor σ u b_u) i d ∈ Ω F L then
                pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
              else 0) / ((Ω F L).card : ℝ) := by
      unfold Theta ThetaUV finE
      simp_rw [← Finset.sum_div]
    rw [hTheta_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_c (Nat.cast_nonneg _)
  -- Combine diagonal and off-diagonal bounds
  calc
    (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
              (fun I => f (restoreColor c η (liftSet I)) -
                f (restoreColor c (recolor η i d) (liftSet I)))) / ((Ω F L).card : ℝ)
        ≤ (∑ c ∈ colorUniv L, (1 / thetaParam C_hc) * (diagSum c + offDiagSum c)) /
            ((Ω F L).card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hsplit_c c) (Nat.cast_nonneg _)
    _ = (1 / thetaParam C_hc) *
          ((∑ c ∈ colorUniv L, diagSum c) / ((Ω F L).card : ℝ) +
            (∑ c ∈ colorUniv L, offDiagSum c) / ((Ω F L).card : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div]
    _ ≤ (1 / thetaParam C_hc) *
          ((4 / (Δ : ℝ)) * finInner (Ω F L) f (Lop F L f) + (11 / (Δ : ℝ)) * Theta F L f) :=
          mul_le_mul_of_nonneg_left (add_le_add hdiag_bound hoff_bound) (by positivity)
    _ = (4 * finInner (Ω F L) f (Lop F L f) + 11 * Theta F L f) / (thetaParam C_hc * (Δ : ℝ)) := by
          field_simp [hθpos.ne', hΔpos.ne']

/-- Pointwise density-shift bound for Step 4, Term 2. -/
lemma step4_term2_pointwise {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {L : V → Finset C}
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (f : (V → C) → ℝ)
    {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η)
    {d : C} (hd : d ∈ ((avail F L η i).erase c).erase (η i)) :
    let η' := recolor η i d
    let H' := F.induce (Uc F L c η' : Set V)
    let lam' := fiberLam F Δ L c η'
    let g' : Finset {v // v ∈ Uc F L c η'} → ℝ := fun I => f (restoreColor c η' (liftSet I))
    bgWeight F Δ L c η *
        (fiberMean F Δ L c f η' -
          hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
            (fun I => f (restoreColor c η' (liftSet I)))) ^ 2 ≤
      bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
        ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
          hcSiteEnergy H' lam' j (hcPoisson H' lam' g') := by
  intro η' H' lam' g'
  have hd_erc : d ∈ (avail F L η i).erase c := Finset.mem_of_mem_erase hd
  have ⟨_, hUc_eq, hkc_eq⟩ := Kc_Uc_kcFactor_recolor_ne_c (Δ := Δ) hi hd_erc
  have hlam'_pos : ∀ u, 0 < lam' u := fiberLam_pos hΔ hdeg hL c η'
  let lam1 : {v // v ∈ Uc F L c η'} → ℝ := fun u => lamTilde F Δ L η u.1
  have hlam1_pos : ∀ u, 0 < lam1 u := fun u => lamTilde_pos hΔ hdeg hL η u.1
  have hZ1_eq : fiberZ F Δ L c η = hcZ H' lam1 :=
    hcZ_induce_congr F hUc_eq.symm (lamTilde F Δ L η)
  have hE1_eq :
      hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
          (fun I => f (restoreColor c η' (liftSet I))) =
        hcE H' lam1 g' :=
    hcE_induce_congr F hUc_eq.symm (lamTilde F Δ L η) (fun S => f (restoreColor c η' S))
  rw [hE1_eq]
  have hZ1_pos : 0 < hcZ H' lam1 := hcZ_pos H' hlam1_pos
  have hZ'_pos : 0 < hcZ H' lam' := hcZ_pos H' hlam'_pos
  -- Density `w(I) = hcProb H' lam1 I / hcProb H' lam' I`
  let w : Finset {v // v ∈ Uc F L c η'} → ℝ := fun I => hcProb H' lam1 I / hcProb H' lam' I
  have hw1 : hcE H' lam' w = 1 := by
    unfold hcE
    have hcongr : ∑ I ∈ indepSets H', hcProb H' lam' I * w I = ∑ I ∈ indepSets H', hcProb H' lam1 I :=
      Finset.sum_congr rfl fun I _ => by
        dsimp only [w]
        exact mul_div_cancel₀ _ (hcProb_pos H' hlam'_pos I).ne'
    rw [hcongr, sum_hcProb H' hlam1_pos]
  have hwg : hcE H' lam' (fun I => w I * g' I) = hcE H' lam1 g' := by
    unfold hcE
    refine Finset.sum_congr rfl fun I _ => ?_
    dsimp only [w]
    rw [← mul_assoc, mul_div_cancel₀ _ (hcProb_pos H' hlam'_pos I).ne']
  let T : Finset {v // v ∈ Uc F L c η'} :=
    Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1)
  have hlam_eq_outside : ∀ j ∉ T, lam1 j = lam' j := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hnadj : ¬ F.Adj i j.1 := fun hadj => hj ⟨Finset.mem_univ j, hadj⟩
    have hav := availCard_recolor_nonadj L hnadj η d
    dsimp only [lam1, lam', fiberLam, η']
    simp only [lamTilde, hav]
  have hw_insert : ∀ (j : {v // v ∈ Uc F L c η'}) (I : Finset {v // v ∈ Uc F L c η'}),
      j ∉ I → w (insert j I) = (lam1 j / lam' j) * w I := by
    intro j I hjI
    dsimp only [w]
    rw [hcProb_insert H' lam1 hjI, hcProb_insert H' lam' hjI]
    ring
  have hwT : ∀ j ∉ T, ∀ I ∈ (indepSets H').filter (fun I => j ∉ I ∧ hcUnblocked H' I j),
      w (insert j I) = w I := by
    intro j hj I hI
    have hjI : j ∉ I := (Finset.mem_filter.mp hI).2.1
    rw [hw_insert j I hjI, hlam_eq_outside j hj, div_self (hlam'_pos j).ne', one_mul]
  have hshift := hc_density_shift H' hlam'_pos g' w hw1 T hwT
  rw [hwg] at hshift
  have hsym_sq : (fiberMean F Δ L c f η' - hcE H' lam1 g') ^ 2 =
      (hcE H' lam1 g' - hcE H' lam' g') ^ 2 := by
    rw [show fiberMean F Δ L c f η' = hcE H' lam' g' from rfl]
    ring
  rw [hsym_sq]
  -- Ratio bounds on `lam1 j / lam' j` for `j ∈ T`
  have hΔ100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hs0_gt : (1 : ℝ) < (Δ : ℝ) / 4 := by linarith
  have hs0_sub_pos : 0 < (Δ : ℝ) / 4 - 1 := by linarith
  have hratio : ∀ j ∈ T,
      let r := lam1 j / lam' j
      Real.exp (-(1 / ((Δ : ℝ) / 4 - 1))) ≤ r ∧
      r ≤ Real.exp (1 / ((Δ : ℝ) / 4 - 1)) ∧
      |r - 1| ≤ 1 / ((Δ : ℝ) / 4 - 1) := by
    intro j hj
    have hadj : F.Adj i j.1 := (Finset.mem_filter.mp hj).2
    have hdiff := availCard_recolor_adj_sub_le_one L hadj η d
    have ha := availCard_ge_quarter_Delta hdeg hL η j.1
    have ha' := availCard_ge_quarter_Delta hdeg hL η' j.1
    have hΛ := Λcap_pos (by omega) hdeg j.1
    exact min_inv_ratio_bounds hs0_gt ha ha' hdiff hΛ
  -- Product bounds on `hcWeight lam1 I / hcWeight lam' I` and `hcZ`
  have hT_card_nat : T.card ≤ Δ := by
    have hsub : T.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ F.neighborFinset i := by
      intro v hv
      rw [Finset.mem_map] at hv
      rcases hv with ⟨j, hj, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hj).2
    calc
      T.card = (T.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
      _ ≤ (F.neighborFinset i).card := Finset.card_le_card hsub
      _ = F.degree i := SimpleGraph.card_neighborFinset_eq_degree F i
      _ ≤ Δ := hdeg i
  have hΔ_div_le : (Δ : ℝ) / ((Δ : ℝ) / 4 - 1) ≤ 25 / 6 := by
    rw [div_le_iff₀ hs0_sub_pos]
    linarith
  have hwt_bounds : ∀ I : Finset {v // v ∈ Uc F L c η'},
      hcWeight lam1 I ≤ Real.exp (25 / 6 : ℝ) * hcWeight lam' I ∧
      hcWeight lam' I ≤ Real.exp (25 / 6 : ℝ) * hcWeight lam1 I := by
    intro I
    have hprod_div : hcWeight lam1 I / hcWeight lam' I = ∏ j ∈ I ∩ T, (lam1 j / lam' j) := by
      unfold hcWeight
      rw [← Finset.prod_div_distrib]
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun j hj hjIT => ?_
      have hjT : j ∉ T := fun h => hjIT (Finset.mem_inter.mpr ⟨hj, h⟩)
      rw [hlam_eq_outside j hjT, div_self (hlam'_pos j).ne']
    have hcard_le : ((I ∩ T).card : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hT_card_nat
    have hprod_hi : ∏ j ∈ I ∩ T, (lam1 j / lam' j) ≤ Real.exp (25 / 6 : ℝ) := by
      calc
        ∏ j ∈ I ∩ T, (lam1 j / lam' j)
            ≤ ∏ _j ∈ I ∩ T, Real.exp (1 / ((Δ : ℝ) / 4 - 1)) := by
              refine Finset.prod_le_prod (fun j _ => div_nonneg (hlam1_pos j).le (hlam'_pos j).le)
                fun j hj => (hratio j (Finset.mem_inter.mp hj).2).2.1
        _ = (Real.exp (1 / ((Δ : ℝ) / 4 - 1))) ^ (I ∩ T).card := Finset.prod_const _
        _ = Real.exp (((I ∩ T).card : ℝ) * (1 / ((Δ : ℝ) / 4 - 1))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (25 / 6 : ℝ) := by
              refine Real.exp_le_exp.mpr ?_
              calc
                ((I ∩ T).card : ℝ) * (1 / ((Δ : ℝ) / 4 - 1))
                    ≤ (Δ : ℝ) * (1 / ((Δ : ℝ) / 4 - 1)) :=
                      mul_le_mul_of_nonneg_right hcard_le (by positivity)
                _ = (Δ : ℝ) / ((Δ : ℝ) / 4 - 1) := by ring
                _ ≤ 25 / 6 := hΔ_div_le
    have hprod_lo : Real.exp (-(25 / 6 : ℝ)) ≤ ∏ j ∈ I ∩ T, (lam1 j / lam' j) := by
      calc
        Real.exp (-(25 / 6 : ℝ))
            ≤ Real.exp (-(((I ∩ T).card : ℝ) * (1 / ((Δ : ℝ) / 4 - 1)))) := by
              refine Real.exp_le_exp.mpr ?_
              have : ((I ∩ T).card : ℝ) * (1 / ((Δ : ℝ) / 4 - 1)) ≤ 25 / 6 := by
                calc
                  ((I ∩ T).card : ℝ) * (1 / ((Δ : ℝ) / 4 - 1))
                      ≤ (Δ : ℝ) * (1 / ((Δ : ℝ) / 4 - 1)) :=
                        mul_le_mul_of_nonneg_right hcard_le (by positivity)
                  _ = (Δ : ℝ) / ((Δ : ℝ) / 4 - 1) := by ring
                  _ ≤ 25 / 6 := hΔ_div_le
              linarith
        _ = (Real.exp (-(1 / ((Δ : ℝ) / 4 - 1)))) ^ (I ∩ T).card := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ = ∏ _j ∈ I ∩ T, Real.exp (-(1 / ((Δ : ℝ) / 4 - 1))) := (Finset.prod_const _).symm
        _ ≤ ∏ j ∈ I ∩ T, (lam1 j / lam' j) := by
              refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun j hj =>
                (hratio j (Finset.mem_inter.mp hj).2).1
    have hw1_pos := hcWeight_pos hlam1_pos I
    have hw'_pos := hcWeight_pos hlam'_pos I
    refine ⟨?_, ?_⟩
    · rw [← div_le_iff₀ hw'_pos, hprod_div]; exact hprod_hi
    · have h1 := mul_le_mul_of_nonneg_right hprod_lo hw'_pos.le
      rw [← hprod_div, div_mul_cancel₀ _ hw'_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (25 / 6 : ℝ)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
      exact h2
  have hZ_ratio : hcZ H' lam' / hcZ H' lam1 ≤ Real.exp (25 / 6 : ℝ) := by
    rw [div_le_iff₀ hZ1_pos]
    unfold hcZ
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => (hwt_bounds I).2
  -- Bound `hcDirichlet H' lam' w`
  have hEw :
      hcDirichlet H' lam' w ≤
        (hcZ H' lam' / hcZ H' lam1) ^ 2 * (5 * Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) := by
    have hDir_eq : hcDirichlet H' lam' w = ∑ j ∈ T, hcSiteEnergy H' lam' j w := by
      unfold hcDirichlet
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
      unfold hcSiteEnergy
      refine Finset.sum_eq_zero fun I hI => ?_
      rw [hwT j hj I hI, sub_self, zero_pow two_ne_zero, mul_zero]
    rw [hDir_eq]
    have hsite_le : ∀ j ∈ T,
        hcSiteEnergy H' lam' j w ≤
          (5 / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
            (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2)) := by
      intro j hj
      have hb_le : hcBirthProb lam' j ≤ 5 / (Δ : ℝ) :=
        (hcBirthProb_le_self hlam'_pos j).trans
          ((lamTilde_le_Λcap F Δ L η' j.1).trans (Λcap_bounds F Δ (by omega) hdeg j.1).2.le)
      have hdiff_sq : ∀ I ∈ (indepSets H').filter (fun I => j ∉ I ∧ hcUnblocked H' I j),
          (w (insert j I) - w I) ^ 2 ≤
            (hcZ H' lam' / hcZ H' lam1) ^ 2 * (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) := by
        intro I hI
        have hjI : j ∉ I := (Finset.mem_filter.mp hI).2.1
        rw [hw_insert j I hjI]
        have hfac : (lam1 j / lam' j) * w I - w I = w I * (lam1 j / lam' j - 1) := by ring
        rw [hfac, mul_pow]
        have hwI_le : w I ≤ (hcZ H' lam' / hcZ H' lam1) * Real.exp (25 / 6 : ℝ) := by
          dsimp only [w]
          unfold hcProb
          have heq : hcWeight lam1 I / hcZ H' lam1 / (hcWeight lam' I / hcZ H' lam') =
              (hcZ H' lam' / hcZ H' lam1) * (hcWeight lam1 I / hcWeight lam' I) := by
            field_simp [hZ1_pos.ne', hZ'_pos.ne', (hcWeight_pos hlam'_pos I).ne']
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hZ'_pos.le hZ1_pos.le)
          rw [div_le_iff₀ (hcWeight_pos hlam'_pos I)]
          exact (hwt_bounds I).1
        have hwI_nn : 0 ≤ w I := div_nonneg (hcProb_nonneg H' hlam1_pos I) (hcProb_pos H' hlam'_pos I).le
        have hsq1 : (w I) ^ 2 ≤ (hcZ H' lam' / hcZ H' lam1) ^ 2 * Real.exp (25 / 3 : ℝ) := by
          calc
            (w I) ^ 2 ≤ ((hcZ H' lam' / hcZ H' lam1) * Real.exp (25 / 6 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hwI_nn hwI_le 2
            _ = (hcZ H' lam' / hcZ H' lam1) ^ 2 * (Real.exp (25 / 6 : ℝ) * Real.exp (25 / 6 : ℝ)) := by
              ring
            _ = (hcZ H' lam' / hcZ H' lam1) ^ 2 * Real.exp (25 / 3 : ℝ) := by
              rw [← Real.exp_add]; congr 2; norm_num
        have hsq2 : (lam1 j / lam' j - 1) ^ 2 ≤ 1 / ((Δ : ℝ) / 4 - 1) ^ 2 := by
          have habs := (hratio j hj).2.2
          calc
            (lam1 j / lam' j - 1) ^ 2 = |lam1 j / lam' j - 1| ^ 2 := (sq_abs _).symm
            _ ≤ (1 / ((Δ : ℝ) / 4 - 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = 1 / ((Δ : ℝ) / 4 - 1) ^ 2 := by rw [one_div_pow]
        calc
          (w I) ^ 2 * (lam1 j / lam' j - 1) ^ 2
              ≤ ((hcZ H' lam' / hcZ H' lam1) ^ 2 * Real.exp (25 / 3 : ℝ)) *
                  (1 / ((Δ : ℝ) / 4 - 1) ^ 2) :=
                mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
          _ = (hcZ H' lam' / hcZ H' lam1) ^ 2 * (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) := by
                ring
      unfold hcSiteEnergy
      calc
        ∑ I ∈ (indepSets H').filter (fun I => j ∉ I ∧ hcUnblocked H' I j),
            hcProb H' lam' I * hcBirthProb lam' j * (w (insert j I) - w I) ^ 2
            ≤ ∑ I ∈ (indepSets H').filter (fun I => j ∉ I ∧ hcUnblocked H' I j),
                hcProb H' lam' I * ((5 / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
                  (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2))) := by
              refine Finset.sum_le_sum fun I hI => ?_
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (hcProb_nonneg H' hlam'_pos I)
              exact mul_le_mul hb_le (hdiff_sq I hI) (sq_nonneg _) (by positivity)
        _ ≤ ∑ I ∈ indepSets H',
              hcProb H' lam' I * ((5 / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
                (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ =>
                mul_nonneg (hcProb_nonneg H' hlam'_pos I) (by positivity)
        _ = (∑ I ∈ indepSets H', hcProb H' lam' I) *
              ((5 / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
                (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2))) := (Finset.sum_mul _ _ _).symm
        _ = (5 / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
              (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2)) := by
              rw [sum_hcProb H' hlam'_pos, one_mul]
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
    have hT_card_r : (T.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hT_card_nat
    calc
      ∑ j ∈ T, hcSiteEnergy H' lam' j w
          ≤ ∑ _j ∈ T, (5 / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
              (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2)) := Finset.sum_le_sum hsite_le
      _ = (T.card : ℝ) * ((5 / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
            (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) * ((5 / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
            (Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2))) :=
            mul_le_mul_of_nonneg_right hT_card_r (by positivity)
      _ = (hcZ H' lam' / hcZ H' lam1) ^ 2 * (5 * Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) := by
            field_simp [hΔpos.ne']
  -- Combine `bgWeight η = bgWeight η' * (Z1 / Z')` with `hEw` and `hZ_ratio`
  have hbg_rel : bgWeight F Δ L c η = bgWeight F Δ L c η' * (hcZ H' lam1 / hcZ H' lam') := by
    unfold bgWeight
    rw [← hkc_eq, hZ1_eq]
    change kcFactor F Δ L c η' * hcZ H' lam1 = kcFactor F Δ L c η' * hcZ H' lam' * (hcZ H' lam1 / hcZ H' lam')
    field_simp [hZ'_pos.ne']
  have hbgEw :
      bgWeight F Δ L c η * hcDirichlet H' lam' w ≤
        bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) := by
    rw [hbg_rel, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (bgWeight_nonneg hΔ hdeg hL c η')
    calc
      (hcZ H' lam1 / hcZ H' lam') * hcDirichlet H' lam' w
          ≤ (hcZ H' lam1 / hcZ H' lam') *
              ((hcZ H' lam' / hcZ H' lam1) ^ 2 * (5 * Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hEw (div_nonneg hZ1_pos.le hZ'_pos.le)
      _ = (hcZ H' lam' / hcZ H' lam1) * (5 * Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) := by
            field_simp [hZ1_pos.ne', hZ'_pos.ne']
      _ ≤ Real.exp (25 / 6 : ℝ) * (5 * Real.exp (25 / 3 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hZ_ratio (by positivity)
      _ = 5 * (Real.exp (25 / 6 : ℝ) * Real.exp (25 / 3 : ℝ)) / ((Δ : ℝ) / 4 - 1) ^ 2 := by ring
      _ = 5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2 := by
            rw [← Real.exp_add]; congr 2; norm_num
  have hEh_nn : 0 ≤ ∑ j ∈ T, hcSiteEnergy H' lam' j (hcPoisson H' lam' g') :=
    Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg H' hlam'_pos j _
  calc
    bgWeight F Δ L c η * (hcE H' lam1 g' - hcE H' lam' g') ^ 2
        ≤ bgWeight F Δ L c η *
            (hcDirichlet H' lam' w * ∑ j ∈ T, hcSiteEnergy H' lam' j (hcPoisson H' lam' g')) :=
          mul_le_mul_of_nonneg_left hshift (bgWeight_nonneg hΔ hdeg hL c η)
    _ = (bgWeight F Δ L c η * hcDirichlet H' lam' w) *
          ∑ j ∈ T, hcSiteEnergy H' lam' j (hcPoisson H' lam' g') := by ring
    _ ≤ (bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2)) *
          ∑ j ∈ T, hcSiteEnergy H' lam' j (hcPoisson H' lam' g') :=
          mul_le_mul_of_nonneg_right hbgEw hEh_nn

/-- **Step 4c (Second term of eq. (4.4): density-shift term `|(ν_{η'} - ν_η)(g_{η'})|²`)**. -/
lemma step4_term2 {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    {L : V → Finset C} (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (f : (V → C) → ℝ) :
    (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            (fiberMean F Δ L c f (recolor η i d) -
              hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2) /
      ((Ω F L).card : ℝ) ≤
      (C2Param / ((thetaParam C_hc) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f) := by
  have hθpos : 0 < thetaParam C_hc := thetaParam_pos C_hc
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have hΔ100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hper_c : ∀ c : C,
      ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              (fiberMean F Δ L c f (recolor η i d) -
                hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                  (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2 ≤
        (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2)) *
          ∑ η ∈ Ω F L, bgWeight F Δ L c η *
            hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
              (fun I => f (restoreColor c η (liftSet I))) := by
    intro c
    -- Apply pointwise density-shift bound and reindex by involution `(η, d) ↔ (recolor η i d, η i)`
    have hstep1 :
        ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
            ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                (fiberMean F Δ L c f (recolor η i d) -
                  hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                    (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2 ≤
          ∑ i : V, ∑ η' ∈ (Ω F L).filter (fun η' => i ∈ Uc F L c η'),
            ∑ _b ∈ ((avail F L η' i).erase c).erase (η' i),
              (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) *
                (bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η') j
                      (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                        (fun I => f (restoreColor c η' (liftSet I))))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hpt :
          ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
              ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                  (fiberMean F Δ L c f (recolor η i d) -
                    hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                      (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2 ≤
            ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
              ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                  (bgWeight F Δ L c (recolor η i d) *
                      (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
                    ∑ j ∈ Finset.univ.filter
                        (fun j : {v // v ∈ Uc F L c (recolor η i d)} => F.Adj i j.1),
                      hcSiteEnergy (F.induce (Uc F L c (recolor η i d) : Set V))
                        (fiberLam F Δ L c (recolor η i d)) j
                        (hcPoisson (F.induce (Uc F L c (recolor η i d) : Set V))
                          (fiberLam F Δ L c (recolor η i d))
                          (fun I => f (restoreColor c (recolor η i d) (liftSet I))))) := by
        refine Finset.sum_le_sum fun η hη => Finset.sum_le_sum fun d hd => ?_
        have hiU : i ∈ Uc F L c η := (Finset.mem_filter.mp hη).2
        have ha1 := availCard_sub_one_pos hΔ hdeg hL η i
        have hcoeff_nn : 0 ≤ pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1)) :=
          div_nonneg (pInv_nonneg F L η i) (by linarith)
        have hpw := step4_term2_pointwise hΔ hdeg hL f hiU hd
        calc
          bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * _
              = (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (bgWeight F Δ L c η * _) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpw hcoeff_nn
      refine hpt.trans_eq ?_
      -- Involution `(η, d) ↔ (recolor η i d, η i)`
      let S := ((Ω F L).filter (fun η => i ∈ Uc F L c η)).sigma
        (fun η => ((avail F L η i).erase c).erase (η i))
      have hinv :
          ∑ p ∈ S,
              (pInv F L p.1 i / (2 * ((availCard F L p.1 i : ℝ) - 1))) *
                (bgWeight F Δ L c (recolor p.1 i p.2) *
                    (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter
                      (fun j : {v // v ∈ Uc F L c (recolor p.1 i p.2)} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c (recolor p.1 i p.2) : Set V))
                      (fiberLam F Δ L c (recolor p.1 i p.2)) j
                      (hcPoisson (F.induce (Uc F L c (recolor p.1 i p.2) : Set V))
                        (fiberLam F Δ L c (recolor p.1 i p.2))
                        (fun I => f (restoreColor c (recolor p.1 i p.2) (liftSet I))))) =
            ∑ p ∈ S,
              (pInv F L p.1 i / (2 * ((availCard F L p.1 i : ℝ) - 1))) *
                (bgWeight F Δ L c p.1 *
                    (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c p.1} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c p.1 : Set V)) (fiberLam F Δ L c p.1) j
                      (hcPoisson (F.induce (Uc F L c p.1 : Set V)) (fiberLam F Δ L c p.1)
                        (fun I => f (restoreColor c p.1 (liftSet I))))) := by
        refine Finset.sum_bij (fun p _ => ⟨recolor p.1 i p.2, p.1 i⟩) ?_ ?_ ?_ ?_
        · rintro ⟨η, d⟩ hp
          simp only [S, Finset.mem_sigma, Finset.mem_filter] at hp ⊢
          rcases hp with ⟨⟨hη, hiU⟩, hd⟩
          have hd_erc : d ∈ (avail F L η i).erase c := Finset.mem_of_mem_erase hd
          have hd_av : d ∈ avail F L η i := Finset.mem_of_mem_erase hd_erc
          have hUc_eq := (Kc_Uc_kcFactor_recolor_ne_c (Δ := Δ) hiU hd_erc).2.1
          refine ⟨⟨recolor_mem_Ω hη hd_av, by rw [hUc_eq]; exact hiU⟩, ?_⟩
          rw [avail_recolor_same, recolor_apply_self, Finset.mem_erase, Finset.mem_erase]
          exact ⟨(Finset.mem_erase.mp hd).1.symm, ((mem_Uc_iff F L c η i).mp hiU).1,
            self_mem_avail hη i⟩
        · rintro ⟨η₁, d₁⟩ _ ⟨η₂, d₂⟩ _ hEq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
          have hη : η₁ = η₂ := by
            ext v
            by_cases hv : v = i
            · subst hv; exact hEq.2
            · have := congrFun hEq.1 v; simpa [recolor, hv] using this
          subst hη
          have hd : d₁ = d₂ := by
            have := congrFun hEq.1 i; simpa [recolor] using this
          subst hd; rfl
        · rintro ⟨η', b⟩ hp
          simp only [S, Finset.mem_sigma, Finset.mem_filter] at hp ⊢
          rcases hp with ⟨⟨hη', hiU'⟩, hb⟩
          have hb_erc : b ∈ (avail F L η' i).erase c := Finset.mem_of_mem_erase hb
          have hb_av : b ∈ avail F L η' i := Finset.mem_of_mem_erase hb_erc
          have hUc_eq := (Kc_Uc_kcFactor_recolor_ne_c (Δ := Δ) hiU' hb_erc).2.1
          refine ⟨⟨recolor η' i b, η' i⟩, ?_, ?_⟩
          · refine ⟨⟨recolor_mem_Ω hη' hb_av, by rw [hUc_eq]; exact hiU'⟩, ?_⟩
            dsimp only
            rw [avail_recolor_same, recolor_apply_self, Finset.mem_erase, Finset.mem_erase]
            exact ⟨(Finset.mem_erase.mp hb).1.symm, ((mem_Uc_iff F L c η' i).mp hiU').1,
              self_mem_avail hη' i⟩
          · simp only [recolor_same, recolor_self, recolor_apply_self]
        · rintro ⟨η, d⟩ _
          rw [pInv_recolor_same, availCard_recolor_same]
      dsimp only [S] at hinv
      rw [Finset.sum_sigma, Finset.sum_sigma] at hinv
      exact hinv
    refine hstep1.trans ?_
    -- Sum out `b` (at most `a_i - 1` terms), bound `pInv ≤ 4 / Δ`, swap `i` and `η'`, count neighbors
    have hstep2 :
        ∑ i : V, ∑ η' ∈ (Ω F L).filter (fun η' => i ∈ Uc F L c η'),
            ∑ _b ∈ ((avail F L η' i).erase c).erase (η' i),
              (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) *
                (bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η') j
                      (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                        (fun I => f (restoreColor c η' (liftSet I))))) ≤
          ∑ η' ∈ Ω F L, bgWeight F Δ L c η' *
            ((2 / (Δ : ℝ)) * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2)) *
            ((Δ : ℝ) * hcDirichlet (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
              (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                (fun I => f (restoreColor c η' (liftSet I))))) := by
      have hdrop_b :
          ∑ i : V, ∑ η' ∈ (Ω F L).filter (fun η' => i ∈ Uc F L c η'),
              ∑ _b ∈ ((avail F L η' i).erase c).erase (η' i),
                (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) *
                  (bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                      hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η') j
                        (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                          (fun I => f (restoreColor c η' (liftSet I))))) ≤
            ∑ i : V, ∑ η' ∈ (Ω F L).filter (fun η' => i ∈ Uc F L c η'),
              (2 / (Δ : ℝ)) *
                (bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η') j
                      (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                        (fun I => f (restoreColor c η' (liftSet I))))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun η' hη' => ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hη'Ω : η' ∈ Ω F L := (Finset.mem_filter.mp hη').1
        have hiU : i ∈ Uc F L c η' := (Finset.mem_filter.mp hη').2
        have hmemc : c ∈ avail F L η' i := ((mem_Uc_iff F L c η' i).mp hiU).2
        have hcard_le : ((((avail F L η' i).erase c).erase (η' i)).card : ℝ) ≤
            (availCard F L η' i : ℝ) - 1 := by
          have h1 : (((avail F L η' i).erase c).erase (η' i)).card ≤ ((avail F L η' i).erase c).card :=
            Finset.card_erase_le
          have h2 : ((avail F L η' i).erase c).card = availCard F L η' i - 1 :=
            Finset.card_erase_of_mem hmemc
          have hpos : 1 ≤ availCard F L η' i := availCard_pos hη'Ω i
          have hcast : (((availCard F L η' i - 1 : ℕ) : ℝ)) = (availCard F L η' i : ℝ) - 1 := by
            rw [Nat.cast_sub hpos, Nat.cast_one]
          have h1r : ((((avail F L η' i).erase c).erase (η' i)).card : ℝ) ≤
              (((avail F L η' i).erase c).card : ℝ) := by exact_mod_cast h1
          rw [h2] at h1r
          linarith
        have ha1 := availCard_sub_one_pos hΔ hdeg hL η' i
        have hp_le := pInv_le_four_div_Delta hΔ hdeg hL η' i
        have hcoeff :
            ((((avail F L η' i).erase c).erase (η' i)).card : ℝ) *
                (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) ≤ 2 / (Δ : ℝ) := by
          calc
            _ ≤ ((availCard F L η' i : ℝ) - 1) *
                  (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_right hcard_le
                  (div_nonneg (pInv_nonneg F L η' i) (by linarith))
            _ = pInv F L η' i / 2 := by field_simp [ha1.ne']
            _ ≤ (4 / (Δ : ℝ)) / 2 := div_le_div_of_nonneg_right hp_le (by norm_num)
            _ = 2 / (Δ : ℝ) := by ring
        have hrhs_nn :
            0 ≤ bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
              ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η') j
                  (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                    (fun I => f (restoreColor c η' (liftSet I)))) :=
          mul_nonneg (mul_nonneg (bgWeight_nonneg hΔ hdeg hL c η') (by positivity))
            (Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg _ (fiberLam_pos hΔ hdeg hL c η') j _)
        exact mul_le_mul_of_nonneg_right hcoeff hrhs_nn
      refine hdrop_b.trans ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun η' _ => ?_
      have hpull :
          ∑ i : V,
              (if i ∈ Uc F L c η' then
                (2 / (Δ : ℝ)) *
                  (bgWeight F Δ L c η' * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                      hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η') j
                        (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                          (fun I => f (restoreColor c η' (liftSet I)))))
              else 0) =
            bgWeight F Δ L c η' *
              ((2 / (Δ : ℝ)) * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2)) *
              ∑ i ∈ Uc F L c η',
                ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                  hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η') j
                    (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                      (fun I => f (restoreColor c η' (liftSet I)))) := by
        rw [← Finset.sum_filter]
        have hU : Finset.univ.filter (fun i => i ∈ Uc F L c η') = Uc F L c η' := by ext i; simp
        rw [hU, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (bgWeight_nonneg hΔ hdeg hL c η') (by positivity))
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      unfold hcDirichlet
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hcSiteEnergy_nonneg _ (fiberLam_pos hΔ hdeg hL c η') j _)
      have hsub : (Uc F L c η').filter (fun i => F.Adj i j.1) ⊆ F.neighborFinset j.1 := by
        intro i hi
        rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hi).2.symm
      have hnat : ((Uc F L c η').filter (fun i => F.Adj i j.1)).card ≤ Δ :=
        (Finset.card_le_card hsub).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg j.1)
      exact_mod_cast hnat
    refine hstep2.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η' _ => ?_
    have hlamCap : ∀ u : {v // v ∈ Uc F L c η'},
        0 < fiberLam F Δ L c η' u ∧ fiberLam F Δ L c η' u ≤ Λcap F Δ u.1 :=
      fun u => ⟨fiberLam_pos hΔ hdeg hL c η' u, lamTilde_le_Λcap F Δ L η' u.1⟩
    have hpois := hcDirichlet_hcPoisson_le (F.induce (Uc F L c η' : Set V))
      (fiberLam_pos hΔ hdeg hL c η') hθpos
      (fun h => fiber_hc_gap F Δ (by omega) hdeg hpad (Uc F L c η') (fiberLam F Δ L c η') hlamCap h)
      (fun I => f (restoreColor c η' (liftSet I)))
    have hcancel :
        bgWeight F Δ L c η' *
            ((2 / (Δ : ℝ)) * (5 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2)) *
            ((Δ : ℝ) * hcDirichlet (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
              (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                (fun I => f (restoreColor c η' (liftSet I))))) =
          bgWeight F Δ L c η' * (10 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
            hcDirichlet (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
              (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Δ L c η')
                (fun I => f (restoreColor c η' (liftSet I)))) := by
      field_simp [hΔpos.ne']
      ring
    rw [hcancel]
    calc
      bgWeight F Δ L c η' * (10 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
          hcDirichlet _ _ (hcPoisson _ _ _)
          ≤ bgWeight F Δ L c η' * (10 * Real.exp (25 / 2 : ℝ) / ((Δ : ℝ) / 4 - 1) ^ 2) *
              ((1 / (thetaParam C_hc) ^ 2) * hcDirichlet _ _ _) :=
            mul_le_mul_of_nonneg_left hpois
              (mul_nonneg (bgWeight_nonneg hΔ hdeg hL c η') (by positivity))
      _ = (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2)) *
            (bgWeight F Δ L c η' * hcDirichlet _ _ _) := by
          have hs1 : (Δ : ℝ) / 4 - 1 ≠ 0 := by linarith
          field_simp [hs1, hθpos.ne']
  -- Combine with Step 1's fiber energy compression and sum over `c ∈ colorUniv L`
  have hDnn : 0 ≤ finInner (Ω F L) f (Lop F L f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg (Ω F L) _
  have hconst_C2 :
      2 * (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2)) ≤
        C2Param / ((thetaParam C_hc) ^ 2 * (Δ : ℝ) ^ 2) := by
    have h024 : (24 / 100 : ℝ) * (Δ : ℝ) ≤ (Δ : ℝ) / 4 - 1 := by linarith
    have hsq024 : ((24 / 100 : ℝ) * (Δ : ℝ)) ^ 2 ≤ ((Δ : ℝ) / 4 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h024 2
    have hden_pos : 0 < ((24 / 100 : ℝ) * (Δ : ℝ)) ^ 2 * (thetaParam C_hc) ^ 2 := by positivity
    have hstep1 :
        2 * (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2)) ≤
          (20 * Real.exp (25 / 2 : ℝ)) / (((24 / 100 : ℝ) * (Δ : ℝ)) ^ 2 * (thetaParam C_hc) ^ 2) := by
      have hmul :
          2 * (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2)) =
            (20 * Real.exp (25 / 2 : ℝ)) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2) := by ring
      rw [hmul]
      refine div_le_div_of_nonneg_left (by positivity) hden_pos ?_
      exact mul_le_mul_of_nonneg_right hsq024 (sq_nonneg _)
    have hstep2 :
        (20 * Real.exp (25 / 2 : ℝ)) / (((24 / 100 : ℝ) * (Δ : ℝ)) ^ 2 * (thetaParam C_hc) ^ 2) =
          (20 * Real.exp (25 / 2 : ℝ) / ((24 / 100 : ℝ) ^ 2)) /
            ((thetaParam C_hc) ^ 2 * (Δ : ℝ) ^ 2) := by
      field_simp [hΔpos.ne', hθpos.ne']
    rw [hstep2] at hstep1
    exact hstep1.trans (div_le_div_of_nonneg_right exp_25_div_2_bound (by positivity))
  calc
    (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            (fiberMean F Δ L c f (recolor η i d) -
              hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2) /
      ((Ω F L).card : ℝ)
        ≤ (∑ c ∈ colorUniv L,
            (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2)) *
              ∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, ∑ b ∈ (avail F L σ i).erase c,
                pInv F L σ i * (f σ - f (recolor σ i b)) ^ 2) / ((Ω F L).card : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => ?_) (Nat.cast_nonneg _)
          exact (hper_c c).trans
            (mul_le_mul_of_nonneg_left (step1_fiber_energy_compression hΔ hdeg hL f c)
              (by positivity))
    _ = (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2)) *
          ∑ c ∈ colorUniv L, finInner (Ω F L) f (Lc F L c f) := by
          rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun c _ => (card_mul_finInner_Lc_eq F L c f).symm
    _ = (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2)) *
          (2 * finInner (Ω F L) f (Lop F L f)) := by
          congr 1
          rw [← finInner_sum_right,
            finInner_congr_right (Ω F L) (fun σ hσ => sum_Lc_eq_two_Lop F L f σ hσ),
            finInner_smul_right]
    _ = (2 * (10 * Real.exp (25 / 2 : ℝ) / (((Δ : ℝ) / 4 - 1) ^ 2 * (thetaParam C_hc) ^ 2))) *
          finInner (Ω F L) f (Lop F L f) := by ring
    _ ≤ (C2Param / ((thetaParam C_hc) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f) :=
          mul_le_mul_of_nonneg_right hconst_C2 hDnn

/-- **Step 4 (Variance sensitivity, eq. (eq:lift-var))**:
`∑_c V_c(f - f_c) ≤ (4 D + 11 Θ(f)) / (θ Δ) + (C_2 / (θ² Δ²)) D`. -/
lemma step4_variance_sensitivity {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    {L : V → Finset C} (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L,
      Vc F L c (fun σ => f σ - liftFc F Δ L f c σ) (fun σ => f σ - liftFc F Δ L f c σ) ≤
      (4 * finInner (Ω F L) f (Lop F L f) + 11 * Theta F L f) / (thetaParam C_hc * (Δ : ℝ)) +
      (C2Param / ((thetaParam C_hc) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f) := by
  have hVc_eq : ∀ c : C,
      Vc F L c (fun σ => f σ - liftFc F Δ L f c σ) (fun σ => f σ - liftFc F Δ L f c σ) =
        (∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c),
          (1 - pInv F L σ i) *
            CovMinusC F L i c (fun τ => f τ - liftFc F Δ L f c τ)
              (fun τ => f τ - liftFc F Δ L f c τ) σ) / ((Ω F L).card : ℝ) := by
    intro c
    unfold Vc finE
    rw [← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  calc
    ∑ c ∈ colorUniv L,
        Vc F L c (fun σ => f σ - liftFc F Δ L f c σ) (fun σ => f σ - liftFc F Δ L f c σ)
        = (∑ c ∈ colorUniv L, ∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c),
            (1 - pInv F L σ i) *
              CovMinusC F L i c (fun τ => f τ - liftFc F Δ L f c τ)
                (fun τ => f τ - liftFc F Δ L f c τ) σ) / ((Ω F L).card : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun c _ => hVc_eq c
    _ ≤ (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              (hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                  (fun I => f (restoreColor c η (liftSet I)) -
                    f (restoreColor c (recolor η i d) (liftSet I))) +
                (fiberMean F Δ L c f (recolor η i d) -
                  hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                    (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2)) /
        ((Ω F L).card : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun c _ => step4_var_couple hΔ hdeg hL f c) (Nat.cast_nonneg _)
    _ = (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I)))) / ((Ω F L).card : ℝ) +
        (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Δ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              (fiberMean F Δ L c f (recolor η i d) -
                hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Δ L c η)
                  (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2) /
          ((Ω F L).card : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_div]
    _ ≤ (4 * finInner (Ω F L) f (Lop F L f) + 11 * Theta F L f) / (thetaParam C_hc * (Δ : ℝ)) +
        (C2Param / ((thetaParam C_hc) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f) :=
          add_le_add (step4_term1 hΔ hdeg hpad hL f) (step4_term2 hΔ hdeg hpad hL f)

end LiftProperties

/-! ### Section 7: Main Theorem — Lemma 4.2 (Exact-Mean Capped Ghost-Color Lift) -/

/-- **Lemma 4.2 (Exact-mean capped ghost-color lift)**:
For every `Δ ≥ 100`, padded graph `(F, L)` with `|L_v| ≥ (5/4) Δ`, and observable `f`,
there exist lifted functions `fc : C → (V → C) → ℝ` (namely `liftFc F Δ L f`) satisfying:
1. Displacement bound: `∑_c ‖f - f_c‖² ≤ (2 / θ) ⟨f, L f⟩`.
2. Good-vertex vanishing: `M_c^{good}(f_c, f_c) = 0` for all `c ∈ colorUniv L`.
3. Bad-vertex mean energy: `∑_c M_c^{bad}(f_c, f_c) ≤ (120 / θ²) ⟨f, L f⟩`.
4. Variance sensitivity: `∑_c V_c(f - f_c, f - f_c) ≤ (4 ⟨f, L f⟩ + 11 Θ(f)) / (θ Δ) + (C_2 / (θ² Δ²)) ⟨f, L f⟩`. -/
theorem ghost_color_lift
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 100 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    (L : V → Finset C)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < τThresh F Δ v)] :
    ∃ fc : C → (V → C) → ℝ,
      (∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ) ≤
        (2 / thetaParam C_hc) * finInner (Ω F L) f (Lop F L f)) ∧
      (∀ c ∈ colorUniv L,
        McPred F L (fun σ v => ¬ ((availCard F L σ v : ℝ) < τThresh F Δ v)) c (fc c) (fc c) = 0) ∧
      (∑ c ∈ colorUniv L,
        McPred F L (fun σ v => (availCard F L σ v : ℝ) < τThresh F Δ v) c (fc c) (fc c) ≤
        (120 / (thetaParam C_hc) ^ 2) * finInner (Ω F L) f (Lop F L f)) ∧
      (∑ c ∈ colorUniv L,
        Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ) ≤
        (4 * finInner (Ω F L) f (Lop F L f) + 11 * Theta F L f) / (thetaParam C_hc * (Δ : ℝ)) +
        (C2Param / ((thetaParam C_hc) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f)) :=
  ⟨liftFc F Δ L f,
    step1_displacement hΔ hdeg hpad hL f,
    fun c _ => step1_good_vanish hΔ hdeg hL f c,
    step3_bad_mean_energy hΔ hdeg hpad hL f,
    step4_variance_sensitivity hΔ hdeg hpad hL f⟩

end ColoringFiveQuarters
