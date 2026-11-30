import ColoringTriangleFree.LiftBasic

/-!
# Capped ghost-colour lift with general caps: Step 1 (fibre energy compression, displacement, good-vertex vanishing)

Port of the corresponding part of `ColoringFiveQuarters.GhostLift` (Lemma 4.2 of the 5/4 paper)
to general caps `Λ`, list surplus `sΔ` and hard-core gap hypothesis (HC); see `LiftBasic`.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section LiftProperties

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {Λ : V → ℝ} {s cm cp θ : ℝ}

/-- **Step 1a (Fiber energy compression, eq. (4.2))**:
`(1/|Ω|) ∑_η W_c(η) E_η(g_η) ≤ ⟨f, L_c f⟩`. -/
lemma step1_fiber_energy_compression {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (f : (V → C) → ℝ) (c : C) :
    ∑ η ∈ Ω F L, bgWeight F Λ L c η *
        hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
          (fun I => f (restoreColor c η (liftSet I))) ≤
      ∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, ∑ b ∈ (avail F L σ i).erase c,
        pInv F L σ i * (f σ - f (recolor σ i b)) ^ 2 := by
  have hrew :
      ∑ η ∈ Ω F L, bgWeight F Λ L c η *
          hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
            (fun I => f (restoreColor c η (liftSet I))) =
        ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          jointWeight F Λ L c η I *
            ∑ i ∈ liftSet I,
              (1 - birthTilde F Λ L η i) *
                (f (restoreColor c η (liftSet I)) -
                  f (recolor (restoreColor c η (liftSet I)) i (η i))) ^ 2 := by
    refine Finset.sum_congr rfl fun η _ => ?_
    calc
      bgWeight F Λ L c η *
          hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
            (fun I => f (restoreColor c η (liftSet I)))
          = ∑ u : {v // v ∈ Uc F L c η},
              bgWeight F Λ L c η *
                hcSiteEnergy (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) u
                  (fun I => f (restoreColor c η (liftSet I))) := by
            unfold hcDirichlet; exact Finset.mul_sum _ _ _
      _ = ∑ u : {v // v ∈ Uc F L c η},
            ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
              if u ∈ I then
                jointWeight F Λ L c η I * (1 - birthTilde F Λ L η u.1) *
                  (f (restoreColor c η (liftSet I)) -
                    f (recolor (restoreColor c η (liftSet I)) u.1 (η u.1))) ^ 2
              else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hcSiteEnergy_eq_death _ (fiberLam_pos hH c η) u, Finset.mul_sum,
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun I _ => ?_
            split_ifs with hu
            · rw [← mul_assoc, ← mul_assoc, ← jointWeight_eq_bgWeight_mul_hcProb hH,
                liftSet_erase, restoreColor_erase]
              rfl
            · simp
      _ = ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
            ∑ u : {v // v ∈ Uc F L c η},
              if u ∈ I then
                jointWeight F Λ L c η I * (1 - birthTilde F Λ L η u.1) *
                  (f (restoreColor c η (liftSet I)) -
                    f (recolor (restoreColor c η (liftSet I)) u.1 (η u.1))) ^ 2
              else 0 := Finset.sum_comm
      _ = ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
            jointWeight F Λ L c η I *
              ∑ i ∈ liftSet I,
                (1 - birthTilde F Λ L η i) *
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
  have hfwd := sum_joint_eq_sum_fwd F Λ L c (fun σ J η =>
    ∑ i ∈ J, (1 - birthTilde F Λ L η i) * (f σ - f (recolor σ i (η i))) ^ 2)
  rw [hfwd]
  refine Finset.sum_le_sum fun σ hσ => ?_
  have h1 :
      ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
          fwdProb F Λ L c σ J *
            ∑ i ∈ J, (1 - birthTilde F Λ L η i) * (f σ - f (recolor σ i (η i))) ^ 2 =
        ∑ i ∈ Kc c σ, ∑ J' ∈ ((Kc c σ).erase i).powerset,
          ∑ η ∈ replaceSet F L c σ (insert i J'),
            fwdProb F Λ L c σ (insert i J') *
              (1 - birthTilde F Λ L σ i) * (f σ - f (recolor σ i (η i))) ^ 2 := by
    have hcongr :
        ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
            fwdProb F Λ L c σ J *
              ∑ i ∈ J, (1 - birthTilde F Λ L η i) * (f σ - f (recolor σ i (η i))) ^ 2 =
          ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
            ∑ i ∈ Kc c σ,
              if i ∈ J then
                fwdProb F Λ L c σ J * (1 - birthTilde F Λ L σ i) *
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
      have hbt : birthTilde F Λ L η i = birthTilde F Λ L σ i := by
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
            fwdProb F Λ L c σ J' * (1 - birthTilde F Λ L σ i) *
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
          fwdProb F Λ L c σ (insert i J') *
            (1 - birthTilde F Λ L σ i) * (f σ - f (recolor σ i (η i))) ^ 2 =
        ∑ b ∈ (avail F L σ i).erase c,
          lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) * (f σ - f (recolor σ i b)) ^ 2 := by
    have hfact :
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
            fwdProb F Λ L c σ (insert i J') *
              (1 - birthTilde F Λ L σ i) * (f σ - f (recolor σ i (η i))) ^ 2 =
          ∑ J' ∈ ((Kc c σ).erase i).powerset,
            ∑ b ∈ (avail F L σ i).erase c, ∑ _η' ∈ replaceSet F L c σ J',
              fwdProbOn F Λ L σ ((Kc c σ).erase i) J' *
                (lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) *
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
            fwdProbOn F Λ L σ ((Kc c σ).erase i) J' *
              (lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) *
                (f σ - f (recolor σ i b)) ^ 2) =
          (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ _η' ∈ replaceSet F L c σ J',
            fwdProbOn F Λ L σ ((Kc c σ).erase i) J') *
            (lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) *
              (f σ - f (recolor σ i b)) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J' _ => (Finset.sum_mul _ _ _).symm
    rw [hpull, sum_fwdProbOn_eq_one hH hσ (Finset.erase_subset i (Kc c σ)), one_mul]
  rw [h2]
  refine Finset.sum_le_sum fun b _ => ?_
  exact mul_le_mul_of_nonneg_right
    (lamTilde_mul_one_sub_birthTilde_le_pInv hH σ i) (sq_nonneg _)

/-- **Step 1b (Displacement bound, first part of eq. (eq:lift-disp))**:
`∑_c ‖f - f_c‖² ≤ (2 / θ) * ⟨f, L f⟩`. -/
lemma step1_displacement {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ)
    (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - liftFc F Λ L f c σ) ≤
      (2 / θ) * finInner (Ω F L) f (Lop F L f) := by
  have hθpos : 0 < θ := hH.hθ
  have hper_c : ∀ c : C,
      finNormSq (Ω F L) (fun σ => f σ - liftFc F Λ L f c σ) ≤
        (1 / θ) * finInner (Ω F L) f (Lc F L c f) := by
    intro c
    have hjensen :
        ∑ σ ∈ Ω F L, (f σ - liftFc F Λ L f c σ) ^ 2 ≤
          ∑ η ∈ Ω F L, bgWeight F Λ L c η *
            hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
              (fun I => f (restoreColor c η (liftSet I))) := by
      have hpt : ∀ σ ∈ Ω F L,
          (f σ - liftFc F Λ L f c σ) ^ 2 ≤
            ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
              fwdProb F Λ L c σ J * (f σ - fiberMean F Λ L c f η) ^ 2 := by
        intro σ hσ
        let S := (Kc c σ).powerset.sigma (fun J => replaceSet F L c σ J)
        have hsum1 : ∑ p ∈ S, fwdProb F Λ L c σ p.1 = 1 := by
          dsimp only [S]
          rw [Finset.sum_sigma]
          exact sum_fwdProb_eq_one hH hσ
        have hdiff : f σ - liftFc F Λ L f c σ =
            ∑ p ∈ S, fwdProb F Λ L c σ p.1 * (f σ - fiberMean F Λ L c f p.2) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
          unfold liftFc
          dsimp only [S]
          rw [Finset.sum_sigma]
        rw [hdiff]
        have hle := sq_sum_mul_le_sum_mul_sq S
          (w := fun p => fwdProb F Λ L c σ p.1)
          (x := fun p => f σ - fiberMean F Λ L c f p.2)
          (fun p _ => fwdProbOn_nonneg hH σ (Kc c σ) p.1) hsum1
        refine hle.trans_eq ?_
        dsimp only [S]
        rw [Finset.sum_sigma]
      calc
        ∑ σ ∈ Ω F L, (f σ - liftFc F Λ L f c σ) ^ 2
            ≤ ∑ σ ∈ Ω F L, ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                fwdProb F Λ L c σ J * (f σ - fiberMean F Λ L c f η) ^ 2 :=
              Finset.sum_le_sum hpt
        _ = ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
              jointWeight F Λ L c η I *
                (f (restoreColor c η (liftSet I)) - fiberMean F Λ L c f η) ^ 2 :=
              (sum_joint_eq_sum_fwd F Λ L c (fun σ _ η => (f σ - fiberMean F Λ L c f η) ^ 2)).symm
        _ = ∑ η ∈ Ω F L, bgWeight F Λ L c η *
              hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I))) := by
              refine Finset.sum_congr rfl fun η _ => ?_
              unfold hcVar fiberMean
              change ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                  jointWeight F Λ L c η I * _ =
                bgWeight F Λ L c η *
                  ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                    hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I * _
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I _ => ?_
              rw [jointWeight_eq_bgWeight_mul_hcProb hH, mul_assoc]
    have hgap :
        ∑ η ∈ Ω F L, bgWeight F Λ L c η *
            hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
              (fun I => f (restoreColor c η (liftSet I))) ≤
          (1 / θ) *
            ∑ η ∈ Ω F L, bgWeight F Λ L c η *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      have hlam : ∀ u : {v // v ∈ Uc F L c η},
          0 < fiberLam F Λ L c η u ∧ fiberLam F Λ L c η u ≤ Λ u.1 :=
        fun u => ⟨fiberLam_pos hH c η u, lamTilde_le_Λcap F Λ L η u.1⟩
      have hg := hH.hHC (Uc F L c η) (fiberLam F Λ L c η) hlam
        (fun I => f (restoreColor c η (liftSet I)))
      have hle :
          hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
              (fun I => f (restoreColor c η (liftSet I))) ≤
            (1 / θ) *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I))) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hθpos]
        exact hg
      calc
        bgWeight F Λ L c η * hcVar _ _ _
            ≤ bgWeight F Λ L c η * ((1 / θ) * hcDirichlet _ _ _) :=
              mul_le_mul_of_nonneg_left hle (bgWeight_nonneg hH c η)
        _ = (1 / θ) * (bgWeight F Λ L c η * hcDirichlet _ _ _) := by ring
    have hcomp := step1_fiber_energy_compression hH f c
    have hcomb :
        ∑ σ ∈ Ω F L, (f σ - liftFc F Λ L f c σ) ^ 2 ≤
          (1 / θ) *
            ∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, ∑ b ∈ (avail F L σ i).erase c,
              pInv F L σ i * (f σ - f (recolor σ i b)) ^ 2 :=
      hjensen.trans (hgap.trans (mul_le_mul_of_nonneg_left hcomp (by positivity)))
    rw [card_mul_finInner_Lc_eq]
    unfold finNormSq finInner finE
    have hsq : ∑ σ ∈ Ω F L, (f σ - liftFc F Λ L f c σ) * (f σ - liftFc F Λ L f c σ) =
        ∑ σ ∈ Ω F L, (f σ - liftFc F Λ L f c σ) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => (sq _).symm
    rw [hsq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcomb (Nat.cast_nonneg _)
  calc
    ∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - liftFc F Λ L f c σ)
        ≤ ∑ c ∈ colorUniv L, (1 / θ) * finInner (Ω F L) f (Lc F L c f) :=
          Finset.sum_le_sum fun c _ => hper_c c
    _ = (1 / θ) * ∑ c ∈ colorUniv L, finInner (Ω F L) f (Lc F L c f) :=
          (Finset.mul_sum _ _ _).symm
    _ = (1 / θ) * (2 * finInner (Ω F L) f (Lop F L f)) := by
          congr 1
          rw [← finInner_sum_right,
            finInner_congr_right (Ω F L) (fun σ hσ => sum_Lc_eq_two_Lop F L f σ hσ),
            finInner_smul_right]
    _ = (2 / θ) * finInner (Ω F L) f (Lop F L f) := by ring

/-- **Step 1c (Good-vertex vanishing, second part of eq. (eq:lift-disp))**:
`M_c^{good}(f_c, f_c) = 0` for every color `c`. -/
lemma step1_good_vanish {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < (1 + 1 / Λ v))] (c : C) :
    McPred F L (fun σ v => ¬ ((availCard F L σ v : ℝ) < (1 + 1 / Λ v))) c
      (liftFc F Λ L f c) (liftFc F Λ L f c) = 0 := by
  unfold McPred
  refine Finset.sum_eq_zero fun v _ => ?_
  unfold finE
  suffices h : ∑ σ ∈ Ω F L,
      (if σ v = c ∧ ¬ ((availCard F L σ v : ℝ) < (1 + 1 / Λ v)) then
        (1 - pInv F L σ v) *
          (liftFc F Λ L f c σ - EvMinusC F L v c (liftFc F Λ L f c) σ) *
          (liftFc F Λ L f c σ - EvMinusC F L v c (liftFc F Λ L f c) σ)
      else 0) = 0 by
    rw [h, zero_div]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  split_ifs with hcond
  · have hα : alphaProb F Λ L σ v = 1 :=
      alphaProb_eq_one_of_not_bad hH L σ v hcond.2
    have hdiff := liftFc_sub_EvMinusC hH f hσ hcond.1
    rw [hα, sub_self, zero_mul] at hdiff
    rw [hdiff, mul_zero]
  · rfl

end LiftProperties

end ColoringTriangleFree
