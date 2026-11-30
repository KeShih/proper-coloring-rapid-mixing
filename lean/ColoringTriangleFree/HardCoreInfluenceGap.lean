import ColoringFiveQuarters.HardCoreGap

/-!
# Lemma H1: an influence bound implies a hard-core spectral gap (general cap constant)

This is the generalisation of `ColoringFiveQuarters.hardCore_field_dynamics_gap`
(there: activities `< 5/Δ`, thinning to `1/20`, gap `(3/4) 20^{-(1+C)}`) to activities
`≤ c₊/Δ` with `c₊ ≥ 1/4`, thinning to `1/(4c₊)`, and gap `θ = (3/4)(4c₊)^{-(1+C)}`.
The thinning calculus (`thinV`, `hasDerivAt_thinV`, ...) is reused unchanged from the 5/4 library.
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

/-- Hard-core gap constant of Lemma H1: `θ(c₊, C) = (3/4) (4 c₊)^{-(1 + C)}`. -/
noncomputable def thetaH1 (cp C : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (4 * cp) ^ (-(1 + C))

lemma thetaH1_pos {cp : ℝ} (hcp : 0 < cp) (C : ℝ) : 0 < thetaH1 cp C := by
  unfold thetaH1
  have : 0 < (4 * cp) ^ (-(1 + C)) := Real.rpow_pos_of_pos (by positivity) _
  positivity

lemma thetaH1_le_one {cp C : ℝ} (hcp : 1 / 4 ≤ cp) (hC : 0 ≤ C) : thetaH1 cp C ≤ 1 := by
  unfold thetaH1
  have h1 : (1 : ℝ) ≤ 4 * cp := by linarith
  have hpow : (4 * cp) ^ (-(1 + C)) ≤ (4 * cp) ^ (0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  rw [Real.rpow_zero] at hpow
  linarith

section FieldDynamics

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Continuity of the thinning variance on `[0, t₀]` for every `t₀ < 1`
(the 5/4 library states this only for `t₀ = 19/20`). -/
lemma continuousOn_thinV_Icc (H : SimpleGraph U) [DecidableRel H.Adj] {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v) (g : Finset U → ℝ) {t₀ : ℝ} (ht₀ : t₀ < 1) :
    ContinuousOn (thinV H lam g) (Set.Icc 0 t₀) := by
  unfold thinV
  refine continuousOn_const.sub (continuousOn_finsetSum _ fun J hJ => ?_)
  refine ContinuousOn.div ?_ (continuousOn_thinPoly0 H (hcProb H lam) J _) ?_
  · exact (continuousOn_id.pow _).mul
      ((continuousOn_thinPoly0 H (fun I => hcProb H lam I * g I) J _).pow 2)
  · intro t ht
    exact (thinW0_pos H hlam (by linarith [ht.2]) hJ).ne'

/-- **Field-dynamics spectral gap from complete spectral independence, general cap constant.**
For a finite simple graph `H` of maximum degree at most `Δ ≥ 1`, activities `0 < λ_v ≤ c₊/Δ`
with `c₊ ≥ 1/4`, and row-sum influence bound `C ≥ 0` over all induced subgraphs and uniform
attenuations `t ∈ (0, 1]`, the unit-rate hard-core heat-bath Laplacian has spectral gap at least
`thetaH1 c₊ C = (3/4) (4 c₊)^{-(1 + C)}`. -/
theorem hardCore_gap_of_influence (H : SimpleGraph U) [DecidableRel H.Adj]
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, H.degree v ≤ Δ)
    (cp : ℝ) (hcp : 1 / 4 ≤ cp) (C : ℝ) (hC : 0 ≤ C) {lam : U → ℝ}
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ cp / (Δ : ℝ))
    (hSI : ∀ (U' : Finset U) (t : ℝ), 0 < t → t ≤ 1 →
      ∀ r : {u // u ∈ U'},
        ∑ u ∈ Finset.univ.erase r,
          |hcInf (H.induce (U' : Set U)) (fun v => t * lam v.1) r u| ≤ C)
    (g : Finset U → ℝ) :
    thetaH1 cp C * hcVar H lam g ≤ hcDirichlet H lam g := by
  have hlamPos : ∀ v, 0 < lam v := fun v => (hlam v).1
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hcp_pos : 0 < cp := by linarith
  -- The boundary case `c₊ = 1/4` is already subcritical.
  rcases eq_or_lt_of_le hcp with hcp_eq | hcp_lt
  · have hsub : ∀ v, 0 < lam v ∧ lam v ≤ 1 / (4 * (Δ : ℝ)) := by
      intro v
      refine ⟨hlamPos v, (hlam v).2.trans (le_of_eq ?_)⟩
      rw [← hcp_eq]; field_simp
    have hgap := hardCore_subcritical_gap H Δ hΔ hdeg hsub g
    have hθ : thetaH1 cp C = 3 / 4 := by
      unfold thetaH1
      rw [← hcp_eq]
      norm_num
    rw [hθ]; exact hgap
  set t₀ : ℝ := 1 - 1 / (4 * cp) with ht₀_def
  have h4cp : (1 : ℝ) < 4 * cp := by linarith
  have h1t₀ : 1 - t₀ = 1 / (4 * cp) := by rw [ht₀_def]; ring
  have h1t₀_pos : 0 < 1 - t₀ := by rw [h1t₀]; positivity
  have ht₀1 : t₀ < 1 := by linarith
  have ht₀0 : 0 < t₀ := by
    have : 1 / (4 * cp) < 1 := by rw [div_lt_one (by positivity)]; exact h4cp
    rw [ht₀_def]; linarith
  -- Step 3a: Monotonicity of `Φ(t) = (1 - t)^{-(1 + C)} V(t)` on `[0, 19/20]`
  let Φ : ℝ → ℝ := fun t => (1 - t) ^ (-(1 + C)) * thinV H lam g t
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t₀) := by
    refine ContinuousOn.mul ?_ (continuousOn_thinV_Icc H hlamPos g ht₀1)
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht => ?_
    left
    linarith [ht.2, ht₀1]
  have hΦ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      ∃ d : ℝ, HasDerivAt Φ d t ∧ 0 ≤ d := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2, ht₀1]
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
  have hΦ_mono : MonotoneOn Φ (Set.Icc 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) hΦ_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, hd, _⟩ := hΦ_deriv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hdn⟩ := hΦ_deriv t ht
      rwa [hd.deriv]
  have hΦ_le : Φ 0 ≤ Φ t₀ :=
    hΦ_mono (Set.left_mem_Icc.mpr ht₀0.le) (Set.right_mem_Icc.mpr ht₀0.le) ht₀0.le
  have hΦ0 : Φ 0 = hcVar H lam g := by
    dsimp only [Φ]
    rw [sub_zero, Real.one_rpow, one_mul, thinV_zero H hlamPos g]
  have h4cp_pos : (0 : ℝ) < 4 * cp := by positivity
  have hΦ19 : Φ t₀ = (4 * cp) ^ (1 + C) * thinV H lam g t₀ := by
    dsimp only [Φ]
    have h1 : (1 - t₀) ^ (-(1 + C)) = (4 * cp) ^ (1 + C) := by
      have hsub : (1 - t₀) = (4 * cp)⁻¹ := by rw [h1t₀, one_div]
      rw [hsub, Real.inv_rpow h4cp_pos.le, ← Real.rpow_neg h4cp_pos.le, neg_neg]
    rw [h1]
  have hV19_ge : (4 * cp) ^ (-(1 + C)) * hcVar H lam g ≤ thinV H lam g t₀ := by
    rw [hΦ0, hΦ19] at hΦ_le
    have hmul := mul_le_mul_of_nonneg_left hΦ_le
      (Real.rpow_pos_of_pos h4cp_pos (-(1 + C))).le
    have hcancel : (4 * cp) ^ (-(1 + C)) * ((4 * cp) ^ (1 + C) * thinV H lam g t₀) =
        thinV H lam g t₀ := by
      rw [← mul_assoc, ← Real.rpow_add h4cp_pos, neg_add_cancel,
        Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  -- Step 3b: Apply Step 1 (`hardCore_subcritical_gap`) at `t = t₀`
  have hV19_le : (3 / 4 : ℝ) * thinV H lam g t₀ ≤ hcDirichlet H lam g := by
    rw [thinV_eq_sum_hcVar H hlamPos g ht₀1, Finset.mul_sum]
    have hstep1 :
        ∑ J ∈ indepSets H, (3 / 4 : ℝ) * (thinW H lam t₀ J *
          hcVar (indGraph H J) (attLam H lam t₀ J) (fun K => g (liftIndep J K))) ≤
        ∑ J ∈ indepSets H, thinW H lam t₀ J *
          hcDirichlet (indGraph H J) (attLam H lam t₀ J) (fun K => g (liftIndep J K)) := by
      refine Finset.sum_le_sum fun J hJ => ?_
      have hdegJ : ∀ v : {u // u ∈ survVerts H J}, (indGraph H J).degree v ≤ Δ :=
        fun v => (indGraph_degree_le H (survVerts H J) v).trans (hdeg v.1)
      have hlamJ : ∀ v : {u // u ∈ survVerts H J},
          0 < attLam H lam t₀ J v ∧ attLam H lam t₀ J v ≤ 1 / (4 * (Δ : ℝ)) := by
        intro v
        dsimp only [attLam]
        constructor
        · exact mul_pos h1t₀_pos (hlamPos v.1)
        · have hv := (hlam v.1).2
          have h1 : (1 - t₀) * lam v.1 ≤ (1 / (4 * cp)) * (cp / (Δ : ℝ)) := by
            rw [h1t₀]
            exact mul_le_mul_of_nonneg_left hv (by positivity)
          have h2 : (1 / (4 * cp)) * (cp / (Δ : ℝ)) = 1 / (4 * (Δ : ℝ)) := by
            field_simp
          linarith
      have hgap := hardCore_subcritical_gap (indGraph H J) Δ hΔ hdegJ hlamJ
        (fun K => g (liftIndep J K))
      have hWnn : 0 ≤ thinW H lam t₀ J :=
        (thinW_pos H hlamPos ht₀0 ht₀1 hJ).le
      calc
        (3 / 4 : ℝ) * (thinW H lam t₀ J *
            hcVar (indGraph H J) (attLam H lam t₀ J) (fun K => g (liftIndep J K)))
            = thinW H lam t₀ J * ((3 / 4 : ℝ) *
                hcVar (indGraph H J) (attLam H lam t₀ J) (fun K => g (liftIndep J K))) := by
              ring
        _ ≤ thinW H lam t₀ J *
              hcDirichlet (indGraph H J) (attLam H lam t₀ J)
                (fun K => g (liftIndep J K)) :=
              mul_le_mul_of_nonneg_left hgap hWnn
    exact hstep1.trans
      (sum_thinW_hcDirichlet_le H hlamPos g ht₀0 ht₀1)
  -- Combine Step 3a and Step 3b
  unfold thetaH1
  calc
    (3 / 4 : ℝ) * (4 * cp) ^ (-(1 + C)) * hcVar H lam g
        = (3 / 4 : ℝ) * ((4 * cp) ^ (-(1 + C)) * hcVar H lam g) := by ring
    _ ≤ (3 / 4 : ℝ) * thinV H lam g t₀ :=
          mul_le_mul_of_nonneg_left hV19_ge (by norm_num)
    _ ≤ hcDirichlet H lam g := hV19_le

end FieldDynamics

end ColoringTriangleFree
