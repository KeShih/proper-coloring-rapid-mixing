import ColoringTriangleFree.LiftStep3

/-!
# Capped ghost-colour lift with general caps: Step 4 (variance sensitivity)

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

lemma Kc_Uc_kcFactor_recolor_ne_c {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η)
    {d : C} (hd : d ∈ (avail F L η i).erase c) :
    Kc c (recolor η i d) = Kc c η ∧
    Uc F L c (recolor η i d) = Uc F L c η ∧
    kcFactor F Λ L c (recolor η i d) = kcFactor F Λ L c η := by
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
  have hkcF : kcFactor F Λ L c (recolor η i d) = kcFactor F Λ L c η := by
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
lemma step4_var_couple {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (f : (V → C) → ℝ) (c : C) :
    ∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c),
        (1 - pInv F L σ i) *
          CovMinusC F L i c (fun τ => f τ - liftFc F Λ L f c τ)
            (fun τ => f τ - liftFc F Λ L f c τ) σ ≤
      ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            (hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) +
              (fiberMean F Λ L c f (recolor η i d) -
                hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                  (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2) := by
  refine Finset.sum_le_sum fun i _ => ?_
  set h : (V → C) → ℝ := fun τ => f τ - liftFc F Λ L f c τ
  have hpt :
      ∀ σ ∈ (Ω F L).filter (fun σ => σ i = c),
        (1 - pInv F L σ i) * CovMinusC F L i c h h σ ≤
        ∑ b₁ ∈ (avail F L σ i).erase c, ∑ b₂ ∈ ((avail F L σ i).erase c).erase b₁,
          ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
              fwdProbOn F Λ L σ ((Kc c σ).erase i) J' *
              ((f (recolor σ i b₁) - fiberMean F Λ L c f (recolor η' i b₁)) -
                (f (recolor σ i b₂) - fiberMean F Λ L c f (recolor η' i b₂))) ^ 2 := by
    intro σ hσf
    rw [Finset.mem_filter] at hσf
    rcases hσf with ⟨hσ, hσi⟩
    have ha1_pos := availCard_sub_one_pos hH σ i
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
    have hsum1 : ∑ p ∈ T, fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1 = 1 := by
      dsimp only [T]
      rw [Finset.sum_sigma]
      exact sum_fwdProbOn_eq_one hH hσ (Finset.erase_subset i (Kc c σ))
    have hdiff :
        h (recolor σ i b₁) - h (recolor σ i b₂) =
          ∑ p ∈ T, fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1 *
            ((f (recolor σ i b₁) - fiberMean F Λ L c f (recolor p.2 i b₁)) -
              (f (recolor σ i b₂) - fiberMean F Λ L c f (recolor p.2 i b₂))) := by
      dsimp only [h]
      rw [liftFc_recolor hσ hσi hb₁, liftFc_recolor hσ hσi hb₂']
      have h1 :
          ∑ p ∈ T, fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1 *
              ((f (recolor σ i b₁) - fiberMean F Λ L c f (recolor p.2 i b₁)) -
                (f (recolor σ i b₂) - fiberMean F Λ L c f (recolor p.2 i b₂))) =
            (∑ p ∈ T, fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1) *
              (f (recolor σ i b₁) - f (recolor σ i b₂)) -
            (∑ p ∈ T, fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1 *
              fiberMean F Λ L c f (recolor p.2 i b₁)) +
            (∑ p ∈ T, fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1 *
              fiberMean F Λ L c f (recolor p.2 i b₂)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [h1, hsum1, one_mul]
      dsimp only [T]
      rw [Finset.sum_sigma, Finset.sum_sigma]
      ring
    have hjens := sq_sum_mul_le_sum_mul_sq T
      (w := fun p => fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1)
      (x := fun p => (f (recolor σ i b₁) - fiberMean F Λ L c f (recolor p.2 i b₁)) -
        (f (recolor σ i b₂) - fiberMean F Λ L c f (recolor p.2 i b₂)))
      (fun p _ => fwdProbOn_nonneg hH σ _ p.1) hsum1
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
                fwdProbOn F Λ L σ ((Kc c σ).erase i) J' *
                  ((f (recolor σ i b₁) - fiberMean F Λ L c f (recolor η' i b₁)) -
                    (f (recolor σ i b₂) - fiberMean F Λ L c f (recolor η' i b₂))) ^ 2 :=
            mul_le_mul_of_nonneg_left hjens hcoeff_nn
      _ = ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
              fwdProbOn F Λ L σ ((Kc c σ).erase i) J' *
              ((f (recolor σ i b₁) - fiberMean F Λ L c f (recolor η' i b₁)) -
                (f (recolor σ i b₂) - fiberMean F Λ L c f (recolor η' i b₂))) ^ 2 := by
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
            fwdProbOn F Λ L r.1.1.1.1 ((Kc c r.1.1.1.1).erase i) r.1.2 *
            ((f (recolor r.1.1.1.1 i r.1.1.1.2) - fiberMean F Λ L c f (recolor r.2 i r.1.1.1.2)) -
              (f (recolor r.1.1.1.1 i r.1.1.2) - fiberMean F Λ L c f (recolor r.2 i r.1.1.2))) ^ 2 =
        ∑ q ∈ S₂,
          (pInv F L q.1.1 i / (2 * ((availCard F L q.1.1 i : ℝ) - 1))) *
            jointWeight F Λ L c q.1.1 q.2 *
            ((f (restoreColor c q.1.1 (liftSet q.2)) - fiberMean F Λ L c f q.1.1) -
              (f (restoreColor c (recolor q.1.1 i q.1.2) (liftSet q.2)) -
                fiberMean F Λ L c f (recolor q.1.1 i q.1.2))) ^ 2 := by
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
          fwdProbOn F Λ L σ ((Kc c σ).erase i) J' =
            jointWeight F Λ L c η (pullSet (Uc F L c η) J') := by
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
              ∏ u ∈ pullSet (Uc F L c η) J', fiberLam F Λ L c η u =
                ∏ k ∈ J', lamTilde F Λ L η k := by
            have h1 : ∏ k ∈ liftSet (pullSet (Uc F L c η) J'), lamTilde F Λ L η k =
                ∏ u ∈ pullSet (Uc F L c η) J', lamTilde F Λ L η u.1 := by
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
            fwdProbOn F Λ L r.1.1.1.1 ((Kc c r.1.1.1.1).erase i) r.1.2 *
            ((f (recolor r.1.1.1.1 i r.1.1.1.2) - fiberMean F Λ L c f (recolor r.2 i r.1.1.1.2)) -
              (f (recolor r.1.1.1.1 i r.1.1.2) - fiberMean F Λ L c f (recolor r.2 i r.1.1.2))) ^ 2 =
        ∑ σ ∈ Aσ, ∑ b₁ ∈ (avail F L σ i).erase c, ∑ b₂ ∈ ((avail F L σ i).erase c).erase b₁,
          ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
              fwdProbOn F Λ L σ ((Kc c σ).erase i) J' *
              ((f (recolor σ i b₁) - fiberMean F Λ L c f (recolor η' i b₁)) -
                (f (recolor σ i b₂) - fiberMean F Λ L c f (recolor η' i b₂))) ^ 2 := by
    dsimp only [S₁]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  have hS2 :
      ∑ q ∈ S₂,
          (pInv F L q.1.1 i / (2 * ((availCard F L q.1.1 i : ℝ) - 1))) *
            jointWeight F Λ L c q.1.1 q.2 *
            ((f (restoreColor c q.1.1 (liftSet q.2)) - fiberMean F Λ L c f q.1.1) -
              (f (restoreColor c (recolor q.1.1 i q.1.2) (liftSet q.2)) -
                fiberMean F Λ L c f (recolor q.1.1 i q.1.2))) ^ 2 =
        ∑ η ∈ Aη, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          ∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
              (fun I => avoidsClosedNbhd F i (liftSet I)),
            (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              jointWeight F Λ L c η I *
              ((f (restoreColor c η (liftSet I)) - fiberMean F Λ L c f η) -
                (f (restoreColor c (recolor η i d) (liftSet I)) -
                  fiberMean F Λ L c f (recolor η i d))) ^ 2 := by
    dsimp only [S₂]
    rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [← hS1, hbij, hS2]
  refine Finset.sum_le_sum fun η _ => Finset.sum_le_sum fun d _ => ?_
  have hdrop :
      ∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
          (fun I => avoidsClosedNbhd F i (liftSet I)),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            jointWeight F Λ L c η I *
            ((f (restoreColor c η (liftSet I)) - fiberMean F Λ L c f η) -
              (f (restoreColor c (recolor η i d) (liftSet I)) -
                fiberMean F Λ L c f (recolor η i d))) ^ 2 ≤
        ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            jointWeight F Λ L c η I *
            ((f (restoreColor c η (liftSet I)) - fiberMean F Λ L c f η) -
              (f (restoreColor c (recolor η i d) (liftSet I)) -
                fiberMean F Λ L c f (recolor η i d))) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ => ?_
    have ha1 := availCard_sub_one_pos hH η i
    exact mul_nonneg (mul_nonneg (div_nonneg (pInv_nonneg F L η i) (by linarith))
      (jointWeight_nonneg hH c η I)) (sq_nonneg _)
  refine hdrop.trans_eq ?_
  have hrew :
      ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            jointWeight F Λ L c η I *
            ((f (restoreColor c η (liftSet I)) - fiberMean F Λ L c f η) -
              (f (restoreColor c (recolor η i d) (liftSet I)) -
                fiberMean F Λ L c f (recolor η i d))) ^ 2 =
        bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
          hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
            (fun I =>
              ((f (restoreColor c η (liftSet I)) -
                  hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                    (fun J => f (restoreColor c η (liftSet J)))) -
                (f (restoreColor c (recolor η i d) (liftSet I)) -
                  fiberMean F Λ L c f (recolor η i d))) ^ 2) := by
    change ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)), _ =
      bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
        ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I * _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [jointWeight_eq_bgWeight_mul_hcProb hH]
    dsimp only [fiberMean]
    ring
  rw [hrew]
  congr 1
  exact hcE_sq_sub_mean_eq_var_add_sq _ (fiberLam_pos hH c η)
    (fun I => f (restoreColor c η (liftSet I)))
    (fun I => f (restoreColor c (recolor η i d) (liftSet I)))
    (fiberMean F Λ L c f (recolor η i d))

/-- **Step 4b (First term of eq. (4.4): variance term `Var_{ν_η}(g_η - g_{η'})`)**. -/
lemma step4_term1 {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ) (f : (V → C) → ℝ) :
    (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
              (fun I => f (restoreColor c η (liftSet I)) -
                f (restoreColor c (recolor η i d) (liftSet I)))) / ((Ω F L).card : ℝ) ≤
      (liftKd s * finInner (Ω F L) f (Lop F L f) + liftKo s * Theta F L f) / (θ * (Δ : ℝ)) := by
  have hθpos : 0 < θ := hH.hθ
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := hH.Δpos
  have hs : 0 < s := hH.hs
  have hKd : 0 < liftKd s := liftKd_pos hs
  have hKo : 0 < liftKo s := liftKo_pos hs
  -- Step 1: Apply `fiber_hc_gap` and expand `hcDirichlet` via deaths into `j.1 = i` and `j.1 ≠ i`.
  let diagSum (c : C) : ℝ :=
    ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
      jointWeight F Λ L c η I *
        ∑ i ∈ liftSet I, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η i) *
            (f (recolor (restoreColor c η (liftSet I)) i (η i)) -
              f (recolor (restoreColor c η (liftSet I)) i d)) ^ 2
  let offDiagSum (c : C) : ℝ :=
    ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
      jointWeight F Λ L c η I *
        ∑ u ∈ liftSet I, ∑ i ∈ (Uc F L c η) \ liftSet I,
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η u) *
              (mixedDiff f (restoreColor c η (liftSet I)) u i (η u) d) ^ 2
  have hsplit_c : ∀ c : C,
      ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) ≤
        (1 / θ) * (diagSum c + offDiagSum c) := by
    intro c
    have hgap_step :
        ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
            ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                  (fun I => f (restoreColor c η (liftSet I)) -
                    f (restoreColor c (recolor η i d) (liftSet I))) ≤
          (1 / θ) *
            ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
              ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                  hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                    (fun I => f (restoreColor c η (liftSet I)) -
                      f (restoreColor c (recolor η i d) (liftSet I))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      have hlam : ∀ u : {v // v ∈ Uc F L c η},
          0 < fiberLam F Λ L c η u ∧ fiberLam F Λ L c η u ≤ Λ u.1 :=
        fun u => ⟨fiberLam_pos hH c η u, lamTilde_le_Λcap F Λ L η u.1⟩
      have hg := hH.hHC (Uc F L c η) (fiberLam F Λ L c η) hlam
        (fun I => f (restoreColor c η (liftSet I)) - f (restoreColor c (recolor η i d) (liftSet I)))
      have hvar_le :
          hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
              (fun I => f (restoreColor c η (liftSet I)) -
                f (restoreColor c (recolor η i d) (liftSet I))) ≤
            (1 / θ) *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hθpos]
        exact hg
      have ha1 := availCard_sub_one_pos hH η i
      have hcoeff_nn : 0 ≤ bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) :=
        mul_nonneg (bgWeight_nonneg hH c η) (div_nonneg (pInv_nonneg F L η i) (by linarith))
      calc
        _ ≤ (bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1)))) *
              ((1 / θ) * hcDirichlet _ _ _) :=
            mul_le_mul_of_nonneg_left hvar_le hcoeff_nn
        _ = (1 / θ) *
              (bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                hcDirichlet _ _ _) := by ring
    refine hgap_step.trans_eq ?_
    congr 1
    -- Expand `hcDirichlet` via deaths and split into diagonal (`j.1 = i`) and off-diagonal (`j.1 ≠ i`)
    have hdir_exp :
        ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
            ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                  (fun I => f (restoreColor c η (liftSet I)) -
                    f (restoreColor c (recolor η i d) (liftSet I))) =
          ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
            jointWeight F Λ L c η I *
              ∑ i ∈ Uc F L c η, ∑ u ∈ liftSet I, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η u) *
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
                  bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                    hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                      (fun I => f (restoreColor c η (liftSet I)) -
                        f (restoreColor c (recolor η i d) (liftSet I)))
              else 0) =
            ∑ i ∈ Uc F L c η, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                jointWeight F Λ L c η I *
                  ∑ u ∈ liftSet I,
                    (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                      (1 - birthTilde F Λ L η u) *
                      ((f (restoreColor c η (liftSet I)) -
                          f (restoreColor c (recolor η i d) (liftSet I))) -
                        (f (restoreColor c η ((liftSet I).erase u)) -
                          f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2 := by
        rw [← Finset.sum_filter]
        have hU : Finset.univ.filter (fun i => i ∈ Uc F L c η) = Uc F L c η := by ext i; simp
        rw [hU]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
        calc
          bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I)))
              = ∑ u : {v // v ∈ Uc F L c η},
                  ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                    if u ∈ I then
                      jointWeight F Λ L c η I *
                        ((pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                          (1 - birthTilde F Λ L η u.1) *
                          ((f (restoreColor c η (liftSet I)) -
                              f (restoreColor c (recolor η i d) (liftSet I))) -
                            (f (restoreColor c η ((liftSet I).erase u.1)) -
                              f (restoreColor c (recolor η i d) ((liftSet I).erase u.1)))) ^ 2)
                    else 0 := by
                unfold hcDirichlet
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [hcSiteEnergy_eq_death _ (fiberLam_pos hH c η) u, Finset.mul_sum,
                  Finset.sum_filter]
                refine Finset.sum_congr rfl fun I _ => ?_
                split_ifs with hu
                · rw [liftSet_erase]
                  have hjw := jointWeight_eq_bgWeight_mul_hcProb hH c η I
                  change bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                      (hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I *
                        (1 - birthTilde F Λ L η u.1) * _) = _
                  rw [hjw]; ring
                · simp
          _ = ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
                jointWeight F Λ L c η I *
                  ∑ u ∈ liftSet I,
                    (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                      (1 - birthTilde F Λ L η u) *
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
            (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η u) *
              ((f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) -
                (f (restoreColor c η ((liftSet I).erase u)) -
                  f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2 =
          (∑ i ∈ liftSet I, ∑ u ∈ liftSet I, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η u) *
              ((f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I))) -
                (f (restoreColor c η ((liftSet I).erase u)) -
                  f (restoreColor c (recolor η i d) ((liftSet I).erase u)))) ^ 2) +
          (∑ i ∈ (Uc F L c η) \ liftSet I, ∑ u ∈ liftSet I,
            ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η u) *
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
              (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η u) *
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
        (liftKd s / (Δ : ℝ)) * finInner (Ω F L) f (Lop F L f) := by
    have hdiag_c : ∀ c : C, diagSum c / ((Ω F L).card : ℝ) ≤ (liftKd s / (Δ : ℝ)) * Vc F L c f f := by
      intro c
      have hfwd := sum_joint_eq_sum_fwd F Λ L c (fun σ J η =>
        ∑ i ∈ J, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η i) *
            (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2)
      have hdiag_le :
          diagSum c ≤
            (liftKd s / (Δ : ℝ)) *
              ∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, (1 - pInv F L σ i) * CovMinusC F L i c f f σ := by
        dsimp only [diagSum]
        rw [hfwd, Finset.mul_sum]
        refine Finset.sum_le_sum fun σ hσ => ?_
        -- Swap `i ∈ J` outside `(J, η)`
        have hswap :
            ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                fwdProb F Λ L c σ J *
                  ∑ i ∈ J, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                    (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                      (1 - birthTilde F Λ L η i) *
                      (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2 =
              ∑ i ∈ Kc c σ, ∑ b₁ ∈ (avail F L σ i).erase c,
                ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                  lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) *
                    (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                    (f (recolor σ i b₁) - f (recolor σ i d)) ^ 2 := by
          have h1 :
              ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                  fwdProb F Λ L c σ J *
                    ∑ i ∈ J, ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                      (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                        (1 - birthTilde F Λ L η i) *
                        (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2 =
                ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                  ∑ i ∈ Kc c σ,
                    if i ∈ J then
                      fwdProb F Λ L c σ J *
                        ∑ d ∈ ((avail F L σ i).erase c).erase (η i),
                          (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                            (1 - birthTilde F Λ L σ i) *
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
            have hbt : birthTilde F Λ L η i = birthTilde F Λ L σ i := by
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
                  fwdProb F Λ L c σ J' *
                    ∑ d ∈ ((avail F L σ i).erase c).erase (η i),
                      (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                        (1 - birthTilde F Λ L σ i) *
                        (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun J' hJ' => Finset.sum_eq_zero fun _ _ => ?_
            have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
            simp [hiJ']
          rw [hzero, zero_add]
          have hfact :
              ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
                  (if i ∈ insert i J' then
                    fwdProb F Λ L c σ (insert i J') *
                      ∑ d ∈ ((avail F L σ i).erase c).erase (η i),
                        (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                          (1 - birthTilde F Λ L σ i) *
                          (f (recolor σ i (η i)) - f (recolor σ i d)) ^ 2
                  else 0) =
                ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ b₁ ∈ (avail F L σ i).erase c,
                  ∑ _η' ∈ replaceSet F L c σ J',
                    fwdProbOn F Λ L σ ((Kc c σ).erase i) J' *
                      ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                        lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) *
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
                  fwdProbOn F Λ L σ ((Kc c σ).erase i) J' *
                    ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                      lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) *
                        (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                        (f (recolor σ i b₁) - f (recolor σ i d)) ^ 2 =
                (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ _η' ∈ replaceSet F L c σ J',
                  fwdProbOn F Λ L σ ((Kc c σ).erase i) J') *
                  ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                    lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) *
                      (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) *
                      (f (recolor σ i b₁) - f (recolor σ i d)) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun J' _ => (Finset.sum_mul _ _ _).symm
          rw [hpull, sum_fwdProbOn_eq_one hH hσ (Finset.erase_subset i (Kc c σ)), one_mul]
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hσi : σ i = c := (mem_Kc_iff c σ i).mp hi
        have ha1_pos := availCard_sub_one_pos hH σ i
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
            (liftKd s / (Δ : ℝ)) * ((1 - pInv F L σ i) * CovMinusC F L i c f f σ) =
              ∑ b₁ ∈ (avail F L σ i).erase c, ∑ d ∈ ((avail F L σ i).erase c).erase b₁,
                ((liftKd s / (Δ : ℝ)) * (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1)))) *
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
        have h1 := lamTilde_mul_one_sub_birthTilde_le_pInv hH σ i
        have h2 : pInv F L σ i ≤ liftKd s / (Δ : ℝ) := by
          unfold liftKd
          rw [div_div]
          exact pInv_le_inv_sΔ hH σ i
        have hp_nn := pInv_nonneg F L σ i
        have hbt_le : 0 ≤ 1 - birthTilde F Λ L σ i := by
          unfold birthTilde
          have hlp := lamTilde_pos hH σ i
          rw [sub_nonneg, div_le_one (by linarith)]
          linarith
        have hlt_nn : 0 ≤ lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) :=
          mul_nonneg (lamTilde_pos hH σ i).le hbt_le
        calc
          lamTilde F Λ L σ i * (1 - birthTilde F Λ L σ i) *
              (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1)))
              ≤ pInv F L σ i * (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_right h1 (div_nonneg hp_nn (by linarith))
          _ ≤ (liftKd s / (Δ : ℝ)) * (pInv F L σ i / (2 * ((availCard F L σ i : ℝ) - 1))) :=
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
      _ ≤ ∑ c ∈ colorUniv L, (liftKd s / (Δ : ℝ)) * Vc F L c f f :=
            Finset.sum_le_sum fun c _ => hdiag_c c
      _ = (liftKd s / (Δ : ℝ)) * ∑ c ∈ colorUniv L, Vc F L c f f := (Finset.mul_sum _ _ _).symm
      _ ≤ (liftKd s / (Δ : ℝ)) * finInner (Ω F L) f (Lop F L f) :=
            mul_le_mul_of_nonneg_left (sum_Vc_le_D F L f) (by positivity)
  -- Bound 2: Off-diagonal sum `∑_c offDiagSum c / |Ω| ≤ (11 / Δ) * Theta F L f`
  have hoff_bound :
      (∑ c ∈ colorUniv L, offDiagSum c) / ((Ω F L).card : ℝ) ≤
        (liftKo s / (Δ : ℝ)) * Theta F L f := by
    have hoff_c : ∀ c : C,
        offDiagSum c ≤
          (liftKo s / (Δ : ℝ)) *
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
              jointWeight F Λ L c η I *
                ∑ u ∈ liftSet I, (1 - birthTilde F Λ L η u) *
                  ∑ i ∈ Finset.univ.erase u,
                    ∑ d ∈ (avail F L (restoreColor c η (liftSet I)) i).erase
                        (restoreColor c η (liftSet I) i),
                      if recolor (recolor (restoreColor c η (liftSet I)) u (η u)) i d ∈ Ω F L then
                        (liftKo s / (Δ : ℝ)) * pInv F L (restoreColor c η (liftSet I)) i *
                          (mixedDiff f (restoreColor c η (liftSet I)) u i (η u) d) ^ 2
                      else 0 := by
        dsimp only [offDiagSum]
        refine Finset.sum_le_sum fun η hη => Finset.sum_le_sum fun I hI => ?_
        refine mul_le_mul_of_nonneg_left ?_ (jointWeight_nonneg hH c η I)
        set σ := restoreColor c η (liftSet I)
        have hσΩ : σ ∈ Ω F L := restoreColor_mem_Ω hη hI
        refine Finset.sum_le_sum fun u hu => ?_
        have hbt_nn : 0 ≤ 1 - birthTilde F Λ L η u := by
          unfold birthTilde
          have hlp := lamTilde_pos hH η u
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
              (liftKo s / (Δ : ℝ)) * pInv F L σ i := by
          have h5 := pInv_le_ratio_mul_pInv hH hσΩ hη i
          have ha1 := availCard_sub_one_pos hH η i
          have ha_lo : (s * (Δ : ℝ)) - 1 ≤ (availCard F L η i : ℝ) - 1 := by
            linarith [availCard_ge_sΔ hH η i]
          have h1s : (0 : ℝ) < 1 + 1 / s := by positivity
          have h5_2 : (1 + 1 / s) / (2 * ((availCard F L η i : ℝ) - 1)) ≤ liftKo s / (Δ : ℝ) := by
            have hden : s * (Δ : ℝ) ≤ 2 * ((availCard F L η i : ℝ) - 1) := by
              linarith [hH.half_le]
            calc
              (1 + 1 / s) / (2 * ((availCard F L η i : ℝ) - 1))
                  ≤ (1 + 1 / s) / (s * (Δ : ℝ)) :=
                    div_le_div_of_nonneg_left h1s.le (by positivity) hden
              _ = liftKo s / (Δ : ℝ) := by
                    unfold liftKo
                    rw [div_div]
          calc
            pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))
                ≤ ((1 + 1 / s) * pInv F L σ i) / (2 * ((availCard F L η i : ℝ) - 1)) :=
                  div_le_div_of_nonneg_right h5 (by linarith)
            _ = ((1 + 1 / s) / (2 * ((availCard F L η i : ℝ) - 1))) * pInv F L σ i := by ring
            _ ≤ (liftKo s / (Δ : ℝ)) * pInv F L σ i :=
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
            (Kc_Uc_kcFactor_recolor_ne_c (Λ := Λ) hiU (Finset.mem_of_mem_erase hd)).2.1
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
          (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (1 - birthTilde F Λ L η u) *
              (mixedDiff f σ u i (η u) d) ^ 2
              = (1 - birthTilde F Λ L η u) *
                  ((pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                    (mixedDiff f σ u i (η u) d) ^ 2) := by ring
          _ ≤ (1 - birthTilde F Λ L η u) *
                (((liftKo s / (Δ : ℝ)) * pInv F L σ i) * (mixedDiff f σ u i (η u) d) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)) hbt_nn
          _ = (1 - birthTilde F Λ L η u) *
                ((liftKo s / (Δ : ℝ)) * pInv F L σ i * (mixedDiff f σ u i (η u) d) ^ 2) := by ring
      refine hpt_off.trans ?_
      -- Reindex via `sum_joint_eq_sum_fwd` and marginalize out `(J \ {u}, η_{-u})`
      let innerRect (σ : V → C) (u : V) (b_u : C) : ℝ :=
        ∑ i ∈ Finset.univ.erase u, ∑ d ∈ (avail F L σ i).erase (σ i),
          if recolor (recolor σ u b_u) i d ∈ Ω F L then
            (liftKo s / (Δ : ℝ)) * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
          else 0
      have hfwd := sum_joint_eq_sum_fwd F Λ L c (fun σ J η =>
        ∑ u ∈ J, (1 - birthTilde F Λ L η u) * innerRect σ u (η u))
      change _ ≤ _
      rw [hfwd, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ hσ => ?_
      have hswap :
          ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
              fwdProb F Λ L c σ J *
                ∑ u ∈ J, (1 - birthTilde F Λ L η u) * innerRect σ u (η u) =
            ∑ u ∈ Kc c σ, ∑ b_u ∈ (avail F L σ u).erase c,
              lamTilde F Λ L σ u * (1 - birthTilde F Λ L σ u) * innerRect σ u b_u := by
        have h1 :
            ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                fwdProb F Λ L c σ J *
                  ∑ u ∈ J, (1 - birthTilde F Λ L η u) * innerRect σ u (η u) =
              ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
                ∑ u ∈ Kc c σ,
                  if u ∈ J then
                    fwdProb F Λ L c σ J * (1 - birthTilde F Λ L σ u) * innerRect σ u (η u)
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
          have hbt : birthTilde F Λ L η u = birthTilde F Λ L σ u := by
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
                fwdProb F Λ L c σ J' * (1 - birthTilde F Λ L σ u) * innerRect σ u (η u)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun J' hJ' => Finset.sum_eq_zero fun _ _ => ?_
          have huJ' : u ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
          simp [huJ']
        rw [hzero, zero_add]
        have hfact :
            ∑ J' ∈ ((Kc c σ).erase u).powerset, ∑ η ∈ replaceSet F L c σ (insert u J'),
                (if u ∈ insert u J' then
                  fwdProb F Λ L c σ (insert u J') * (1 - birthTilde F Λ L σ u) * innerRect σ u (η u)
                else 0) =
              ∑ J' ∈ ((Kc c σ).erase u).powerset, ∑ b_u ∈ (avail F L σ u).erase c,
                ∑ _η' ∈ replaceSet F L c σ J',
                  fwdProbOn F Λ L σ ((Kc c σ).erase u) J' *
                    (lamTilde F Λ L σ u * (1 - birthTilde F Λ L σ u) * innerRect σ u b_u) := by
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
                fwdProbOn F Λ L σ ((Kc c σ).erase u) J' *
                  (lamTilde F Λ L σ u * (1 - birthTilde F Λ L σ u) * innerRect σ u b_u) =
              (∑ J' ∈ ((Kc c σ).erase u).powerset, ∑ _η' ∈ replaceSet F L c σ J',
                fwdProbOn F Λ L σ ((Kc c σ).erase u) J') *
                (lamTilde F Λ L σ u * (1 - birthTilde F Λ L σ u) * innerRect σ u b_u) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun J' _ => (Finset.sum_mul _ _ _).symm
        rw [hpull, sum_fwdProbOn_eq_one hH hσ (Finset.erase_subset u (Kc c σ)), one_mul]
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
        lamTilde F Λ L σ u * (1 - birthTilde F Λ L σ u) * innerRect σ u b_u
            ≤ pInv F L σ u * innerRect σ u b_u :=
              mul_le_mul_of_nonneg_right
                (lamTilde_mul_one_sub_birthTilde_le_pInv hH σ u) hinner_nn
        _ = (liftKo s / (Δ : ℝ)) *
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
          (liftKo s / (Δ : ℝ)) *
            ∑ u : V, ∑ i ∈ Finset.univ.erase u, ∑ σ ∈ Ω F L,
              ∑ b_u ∈ (avail F L σ u).erase (σ u), ∑ d ∈ (avail F L σ i).erase (σ i),
                if recolor (recolor σ u b_u) i d ∈ Ω F L then
                  pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                else 0 := by
      calc
        ∑ c ∈ colorUniv L, offDiagSum c
            ≤ ∑ c ∈ colorUniv L, (liftKo s / (Δ : ℝ)) *
                ∑ σ ∈ Ω F L, ∑ u ∈ Kc c σ, ∑ b_u ∈ (avail F L σ u).erase (σ u),
                  ∑ i ∈ Finset.univ.erase u, ∑ d ∈ (avail F L σ i).erase (σ i),
                    if recolor (recolor σ u b_u) i d ∈ Ω F L then
                      pInv F L σ u * pInv F L σ i * (mixedDiff f σ u i b_u d) ^ 2
                    else 0 := Finset.sum_le_sum fun c _ => hoff_c c
        _ = (liftKo s / (Δ : ℝ)) *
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
        _ = (liftKo s / (Δ : ℝ)) *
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
        _ = (liftKo s / (Δ : ℝ)) *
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
          bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
              (fun I => f (restoreColor c η (liftSet I)) -
                f (restoreColor c (recolor η i d) (liftSet I)))) / ((Ω F L).card : ℝ)
        ≤ (∑ c ∈ colorUniv L, (1 / θ) * (diagSum c + offDiagSum c)) /
            ((Ω F L).card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hsplit_c c) (Nat.cast_nonneg _)
    _ = (1 / θ) *
          ((∑ c ∈ colorUniv L, diagSum c) / ((Ω F L).card : ℝ) +
            (∑ c ∈ colorUniv L, offDiagSum c) / ((Ω F L).card : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div]
    _ ≤ (1 / θ) *
          ((liftKd s / (Δ : ℝ)) * finInner (Ω F L) f (Lop F L f) + (liftKo s / (Δ : ℝ)) * Theta F L f) :=
          mul_le_mul_of_nonneg_left (add_le_add hdiag_bound hoff_bound) (by positivity)
    _ = (liftKd s * finInner (Ω F L) f (Lop F L f) + liftKo s * Theta F L f) / (θ * (Δ : ℝ)) := by
          field_simp [hθpos.ne', hΔpos.ne']

/-- Pointwise density-shift bound for Step 4, Term 2. -/
lemma step4_term2_pointwise {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (f : (V → C) → ℝ)
    {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η)
    {d : C} (hd : d ∈ ((avail F L η i).erase c).erase (η i)) :
    let η' := recolor η i d
    let H' := F.induce (Uc F L c η' : Set V)
    let lam' := fiberLam F Λ L c η'
    let g' : Finset {v // v ∈ Uc F L c η'} → ℝ := fun I => f (restoreColor c η' (liftSet I))
    bgWeight F Λ L c η *
        (fiberMean F Λ L c f η' -
          hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
            (fun I => f (restoreColor c η' (liftSet I)))) ^ 2 ≤
      bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
        ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
          hcSiteEnergy H' lam' j (hcPoisson H' lam' g') := by
  intro η' H' lam' g'
  have hd_erc : d ∈ (avail F L η i).erase c := Finset.mem_of_mem_erase hd
  have ⟨_, hUc_eq, hkc_eq⟩ := Kc_Uc_kcFactor_recolor_ne_c (Λ := Λ) hi hd_erc
  have hlam'_pos : ∀ u, 0 < lam' u := fiberLam_pos hH c η'
  let lam1 : {v // v ∈ Uc F L c η'} → ℝ := fun u => lamTilde F Λ L η u.1
  have hlam1_pos : ∀ u, 0 < lam1 u := fun u => lamTilde_pos hH η u.1
  have hZ1_eq : fiberZ F Λ L c η = hcZ H' lam1 :=
    hcZ_induce_congr F hUc_eq.symm (lamTilde F Λ L η)
  have hE1_eq :
      hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
          (fun I => f (restoreColor c η' (liftSet I))) =
        hcE H' lam1 g' :=
    hcE_induce_congr F hUc_eq.symm (lamTilde F Λ L η) (fun S => f (restoreColor c η' S))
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
  have hsym_sq : (fiberMean F Λ L c f η' - hcE H' lam1 g') ^ 2 =
      (hcE H' lam1 g' - hcE H' lam' g') ^ 2 := by
    rw [show fiberMean F Λ L c f η' = hcE H' lam' g' from rfl]
    ring
  rw [hsym_sq]
  -- Ratio bounds on `lam1 j / lam' j` for `j ∈ T`
  have hs : 0 < s := hH.hs
  have hcp : 0 < cp := hH.hcp
  have hΔpos' : (0 : ℝ) < (Δ : ℝ) := hH.Δpos
  have hs0_gt : (1 : ℝ) < (s * (Δ : ℝ)) := by linarith [hH.hsΔ]
  have hs0_sub_pos : 0 < (s * (Δ : ℝ)) - 1 := by linarith
  have hratio : ∀ j ∈ T,
      let r := lam1 j / lam' j
      Real.exp (-(1 / ((s * (Δ : ℝ)) - 1))) ≤ r ∧
      r ≤ Real.exp (1 / ((s * (Δ : ℝ)) - 1)) ∧
      |r - 1| ≤ 1 / ((s * (Δ : ℝ)) - 1) := by
    intro j hj
    have hadj : F.Adj i j.1 := (Finset.mem_filter.mp hj).2
    have hdiff := availCard_recolor_adj_sub_le_one L hadj η d
    have ha := availCard_ge_sΔ hH η j.1
    have ha' := availCard_ge_sΔ hH η' j.1
    have hΛ := Λcap_pos hH j.1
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
      _ ≤ Δ := hH.hdeg i
  have hΔ_div_le : (Δ : ℝ) / ((s * (Δ : ℝ)) - 1) ≤ 2 / s := by
    rw [div_le_iff₀ hs0_sub_pos]
    have h1 : (2 / s) * (s * (Δ : ℝ) / 2) = (Δ : ℝ) := by field_simp
    have h2 : (2 / s) * (s * (Δ : ℝ) / 2) ≤ (2 / s) * (s * (Δ : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hH.half_le (by positivity)
    linarith
  have hwt_bounds : ∀ I : Finset {v // v ∈ Uc F L c η'},
      hcWeight lam1 I ≤ Real.exp (2 / s : ℝ) * hcWeight lam' I ∧
      hcWeight lam' I ≤ Real.exp (2 / s : ℝ) * hcWeight lam1 I := by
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
    have hprod_hi : ∏ j ∈ I ∩ T, (lam1 j / lam' j) ≤ Real.exp (2 / s : ℝ) := by
      calc
        ∏ j ∈ I ∩ T, (lam1 j / lam' j)
            ≤ ∏ _j ∈ I ∩ T, Real.exp (1 / ((s * (Δ : ℝ)) - 1)) := by
              refine Finset.prod_le_prod (fun j _ => div_nonneg (hlam1_pos j).le (hlam'_pos j).le)
                fun j hj => (hratio j (Finset.mem_inter.mp hj).2).2.1
        _ = (Real.exp (1 / ((s * (Δ : ℝ)) - 1))) ^ (I ∩ T).card := Finset.prod_const _
        _ = Real.exp (((I ∩ T).card : ℝ) * (1 / ((s * (Δ : ℝ)) - 1))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (2 / s : ℝ) := by
              refine Real.exp_le_exp.mpr ?_
              calc
                ((I ∩ T).card : ℝ) * (1 / ((s * (Δ : ℝ)) - 1))
                    ≤ (Δ : ℝ) * (1 / ((s * (Δ : ℝ)) - 1)) :=
                      mul_le_mul_of_nonneg_right hcard_le (by positivity)
                _ = (Δ : ℝ) / ((s * (Δ : ℝ)) - 1) := by ring
                _ ≤ 2 / s := hΔ_div_le
    have hprod_lo : Real.exp (-(2 / s : ℝ)) ≤ ∏ j ∈ I ∩ T, (lam1 j / lam' j) := by
      calc
        Real.exp (-(2 / s : ℝ))
            ≤ Real.exp (-(((I ∩ T).card : ℝ) * (1 / ((s * (Δ : ℝ)) - 1)))) := by
              refine Real.exp_le_exp.mpr ?_
              have : ((I ∩ T).card : ℝ) * (1 / ((s * (Δ : ℝ)) - 1)) ≤ 2 / s := by
                calc
                  ((I ∩ T).card : ℝ) * (1 / ((s * (Δ : ℝ)) - 1))
                      ≤ (Δ : ℝ) * (1 / ((s * (Δ : ℝ)) - 1)) :=
                        mul_le_mul_of_nonneg_right hcard_le (by positivity)
                  _ = (Δ : ℝ) / ((s * (Δ : ℝ)) - 1) := by ring
                  _ ≤ 2 / s := hΔ_div_le
              linarith
        _ = (Real.exp (-(1 / ((s * (Δ : ℝ)) - 1)))) ^ (I ∩ T).card := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ = ∏ _j ∈ I ∩ T, Real.exp (-(1 / ((s * (Δ : ℝ)) - 1))) := (Finset.prod_const _).symm
        _ ≤ ∏ j ∈ I ∩ T, (lam1 j / lam' j) := by
              refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun j hj =>
                (hratio j (Finset.mem_inter.mp hj).2).1
    have hw1_pos := hcWeight_pos hlam1_pos I
    have hw'_pos := hcWeight_pos hlam'_pos I
    refine ⟨?_, ?_⟩
    · rw [← div_le_iff₀ hw'_pos, hprod_div]; exact hprod_hi
    · have h1 := mul_le_mul_of_nonneg_right hprod_lo hw'_pos.le
      rw [← hprod_div, div_mul_cancel₀ _ hw'_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 / s : ℝ)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
      exact h2
  have hZ_ratio : hcZ H' lam' / hcZ H' lam1 ≤ Real.exp (2 / s : ℝ) := by
    rw [div_le_iff₀ hZ1_pos]
    unfold hcZ
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => (hwt_bounds I).2
  -- Bound `hcDirichlet H' lam' w`
  have hEw :
      hcDirichlet H' lam' w ≤
        (hcZ H' lam' / hcZ H' lam1) ^ 2 * (cp * Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) := by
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
          (cp / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
            (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2)) := by
      intro j hj
      have hb_le : hcBirthProb lam' j ≤ cp / (Δ : ℝ) :=
        (hcBirthProb_le_self hlam'_pos j).trans
          ((lamTilde_le_Λcap F Λ L η' j.1).trans (hH.hΛhi j.1))
      have hdiff_sq : ∀ I ∈ (indepSets H').filter (fun I => j ∉ I ∧ hcUnblocked H' I j),
          (w (insert j I) - w I) ^ 2 ≤
            (hcZ H' lam' / hcZ H' lam1) ^ 2 * (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) := by
        intro I hI
        have hjI : j ∉ I := (Finset.mem_filter.mp hI).2.1
        rw [hw_insert j I hjI]
        have hfac : (lam1 j / lam' j) * w I - w I = w I * (lam1 j / lam' j - 1) := by ring
        rw [hfac, mul_pow]
        have hwI_le : w I ≤ (hcZ H' lam' / hcZ H' lam1) * Real.exp (2 / s : ℝ) := by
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
        have hsq1 : (w I) ^ 2 ≤ (hcZ H' lam' / hcZ H' lam1) ^ 2 * Real.exp (4 / s : ℝ) := by
          calc
            (w I) ^ 2 ≤ ((hcZ H' lam' / hcZ H' lam1) * Real.exp (2 / s : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hwI_nn hwI_le 2
            _ = (hcZ H' lam' / hcZ H' lam1) ^ 2 * (Real.exp (2 / s : ℝ) * Real.exp (2 / s : ℝ)) := by
              ring
            _ = (hcZ H' lam' / hcZ H' lam1) ^ 2 * Real.exp (4 / s : ℝ) := by
              rw [← Real.exp_add]; congr 2; ring
        have hsq2 : (lam1 j / lam' j - 1) ^ 2 ≤ 1 / ((s * (Δ : ℝ)) - 1) ^ 2 := by
          have habs := (hratio j hj).2.2
          calc
            (lam1 j / lam' j - 1) ^ 2 = |lam1 j / lam' j - 1| ^ 2 := (sq_abs _).symm
            _ ≤ (1 / ((s * (Δ : ℝ)) - 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = 1 / ((s * (Δ : ℝ)) - 1) ^ 2 := by rw [one_div_pow]
        calc
          (w I) ^ 2 * (lam1 j / lam' j - 1) ^ 2
              ≤ ((hcZ H' lam' / hcZ H' lam1) ^ 2 * Real.exp (4 / s : ℝ)) *
                  (1 / ((s * (Δ : ℝ)) - 1) ^ 2) :=
                mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
          _ = (hcZ H' lam' / hcZ H' lam1) ^ 2 * (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) := by
                ring
      unfold hcSiteEnergy
      calc
        ∑ I ∈ (indepSets H').filter (fun I => j ∉ I ∧ hcUnblocked H' I j),
            hcProb H' lam' I * hcBirthProb lam' j * (w (insert j I) - w I) ^ 2
            ≤ ∑ I ∈ (indepSets H').filter (fun I => j ∉ I ∧ hcUnblocked H' I j),
                hcProb H' lam' I * ((cp / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
                  (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2))) := by
              refine Finset.sum_le_sum fun I hI => ?_
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (hcProb_nonneg H' hlam'_pos I)
              exact mul_le_mul hb_le (hdiff_sq I hI) (sq_nonneg _) (by positivity)
        _ ≤ ∑ I ∈ indepSets H',
              hcProb H' lam' I * ((cp / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
                (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ =>
                mul_nonneg (hcProb_nonneg H' hlam'_pos I) (by positivity)
        _ = (∑ I ∈ indepSets H', hcProb H' lam' I) *
              ((cp / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
                (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2))) := (Finset.sum_mul _ _ _).symm
        _ = (cp / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
              (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2)) := by
              rw [sum_hcProb H' hlam'_pos, one_mul]
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := hH.Δpos
    have hT_card_r : (T.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hT_card_nat
    calc
      ∑ j ∈ T, hcSiteEnergy H' lam' j w
          ≤ ∑ _j ∈ T, (cp / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
              (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2)) := Finset.sum_le_sum hsite_le
      _ = (T.card : ℝ) * ((cp / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
            (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Δ : ℝ) * ((cp / (Δ : ℝ)) * ((hcZ H' lam' / hcZ H' lam1) ^ 2 *
            (Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2))) :=
            mul_le_mul_of_nonneg_right hT_card_r
              (mul_nonneg (div_nonneg hcp.le hΔpos.le)
                (mul_nonneg (sq_nonneg _) (div_nonneg (Real.exp_pos _).le (sq_nonneg _))))
      _ = (hcZ H' lam' / hcZ H' lam1) ^ 2 * (cp * Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) := by
            have hcancel : (Δ : ℝ) * (cp / (Δ : ℝ)) = cp := by
              rw [mul_comm, div_mul_cancel₀ _ hΔpos.ne']
            rw [← mul_assoc, hcancel]
            ring
  -- Combine `bgWeight η = bgWeight η' * (Z1 / Z')` with `hEw` and `hZ_ratio`
  have hbg_rel : bgWeight F Λ L c η = bgWeight F Λ L c η' * (hcZ H' lam1 / hcZ H' lam') := by
    unfold bgWeight
    rw [← hkc_eq, hZ1_eq]
    change kcFactor F Λ L c η' * hcZ H' lam1 = kcFactor F Λ L c η' * hcZ H' lam' * (hcZ H' lam1 / hcZ H' lam')
    field_simp [hZ'_pos.ne']
  have hbgEw :
      bgWeight F Λ L c η * hcDirichlet H' lam' w ≤
        bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) := by
    rw [hbg_rel, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (bgWeight_nonneg hH c η')
    calc
      (hcZ H' lam1 / hcZ H' lam') * hcDirichlet H' lam' w
          ≤ (hcZ H' lam1 / hcZ H' lam') *
              ((hcZ H' lam' / hcZ H' lam1) ^ 2 * (cp * Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hEw (div_nonneg hZ1_pos.le hZ'_pos.le)
      _ = (hcZ H' lam' / hcZ H' lam1) * (cp * Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) := by
            field_simp [hZ1_pos.ne', hZ'_pos.ne']
      _ ≤ Real.exp (2 / s : ℝ) * (cp * Real.exp (4 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hZ_ratio (by positivity)
      _ = cp * (Real.exp (2 / s : ℝ) * Real.exp (4 / s : ℝ)) / ((s * (Δ : ℝ)) - 1) ^ 2 := by ring
      _ = cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2 := by
            rw [← Real.exp_add, show (2 / s + 4 / s : ℝ) = 6 / s by ring]
  have hEh_nn : 0 ≤ ∑ j ∈ T, hcSiteEnergy H' lam' j (hcPoisson H' lam' g') :=
    Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg H' hlam'_pos j _
  calc
    bgWeight F Λ L c η * (hcE H' lam1 g' - hcE H' lam' g') ^ 2
        ≤ bgWeight F Λ L c η *
            (hcDirichlet H' lam' w * ∑ j ∈ T, hcSiteEnergy H' lam' j (hcPoisson H' lam' g')) :=
          mul_le_mul_of_nonneg_left hshift (bgWeight_nonneg hH c η)
    _ = (bgWeight F Λ L c η * hcDirichlet H' lam' w) *
          ∑ j ∈ T, hcSiteEnergy H' lam' j (hcPoisson H' lam' g') := by ring
    _ ≤ (bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2)) *
          ∑ j ∈ T, hcSiteEnergy H' lam' j (hcPoisson H' lam' g') :=
          mul_le_mul_of_nonneg_right hbgEw hEh_nn

/-- **Step 4c (Second term of eq. (4.4): density-shift term `|(ν_{η'} - ν_η)(g_{η'})|²`)**. -/
lemma step4_term2 {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ) (f : (V → C) → ℝ) :
    (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            (fiberMean F Λ L c f (recolor η i d) -
              hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2) /
      ((Ω F L).card : ℝ) ≤
      (liftC2 s cp / ((θ) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f) := by
  have hθpos : 0 < θ := hH.hθ
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := hH.Δpos
  have hs : 0 < s := hH.hs
  have hcp : 0 < cp := hH.hcp
  have hsub1 : 0 < (s * (Δ : ℝ)) - 1 := hH.sub_one_pos
  have hper_c : ∀ c : C,
      ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              (fiberMean F Λ L c f (recolor η i d) -
                hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                  (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2 ≤
        ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2)) *
          ∑ η ∈ Ω F L, bgWeight F Λ L c η *
            hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
              (fun I => f (restoreColor c η (liftSet I))) := by
    intro c
    -- Apply pointwise density-shift bound and reindex by involution `(η, d) ↔ (recolor η i d, η i)`
    have hstep1 :
        ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
            ∑ d ∈ ((avail F L η i).erase c).erase (η i),
              bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                (fiberMean F Λ L c f (recolor η i d) -
                  hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                    (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2 ≤
          ∑ i : V, ∑ η' ∈ (Ω F L).filter (fun η' => i ∈ Uc F L c η'),
            ∑ _b ∈ ((avail F L η' i).erase c).erase (η' i),
              (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) *
                (bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η') j
                      (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                        (fun I => f (restoreColor c η' (liftSet I))))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hpt :
          ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
              ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                  (fiberMean F Λ L c f (recolor η i d) -
                    hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                      (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2 ≤
            ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
              ∑ d ∈ ((avail F L η i).erase c).erase (η i),
                (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
                  (bgWeight F Λ L c (recolor η i d) *
                      (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
                    ∑ j ∈ Finset.univ.filter
                        (fun j : {v // v ∈ Uc F L c (recolor η i d)} => F.Adj i j.1),
                      hcSiteEnergy (F.induce (Uc F L c (recolor η i d) : Set V))
                        (fiberLam F Λ L c (recolor η i d)) j
                        (hcPoisson (F.induce (Uc F L c (recolor η i d) : Set V))
                          (fiberLam F Λ L c (recolor η i d))
                          (fun I => f (restoreColor c (recolor η i d) (liftSet I))))) := by
        refine Finset.sum_le_sum fun η hη => Finset.sum_le_sum fun d hd => ?_
        have hiU : i ∈ Uc F L c η := (Finset.mem_filter.mp hη).2
        have ha1 := availCard_sub_one_pos hH η i
        have hcoeff_nn : 0 ≤ pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1)) :=
          div_nonneg (pInv_nonneg F L η i) (by linarith)
        have hpw := step4_term2_pointwise hH f hiU hd
        calc
          bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * _
              = (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) * (bgWeight F Λ L c η * _) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hpw hcoeff_nn
      refine hpt.trans_eq ?_
      -- Involution `(η, d) ↔ (recolor η i d, η i)`
      let S := ((Ω F L).filter (fun η => i ∈ Uc F L c η)).sigma
        (fun η => ((avail F L η i).erase c).erase (η i))
      have hinv :
          ∑ p ∈ S,
              (pInv F L p.1 i / (2 * ((availCard F L p.1 i : ℝ) - 1))) *
                (bgWeight F Λ L c (recolor p.1 i p.2) *
                    (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter
                      (fun j : {v // v ∈ Uc F L c (recolor p.1 i p.2)} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c (recolor p.1 i p.2) : Set V))
                      (fiberLam F Λ L c (recolor p.1 i p.2)) j
                      (hcPoisson (F.induce (Uc F L c (recolor p.1 i p.2) : Set V))
                        (fiberLam F Λ L c (recolor p.1 i p.2))
                        (fun I => f (restoreColor c (recolor p.1 i p.2) (liftSet I))))) =
            ∑ p ∈ S,
              (pInv F L p.1 i / (2 * ((availCard F L p.1 i : ℝ) - 1))) *
                (bgWeight F Λ L c p.1 *
                    (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c p.1} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c p.1 : Set V)) (fiberLam F Λ L c p.1) j
                      (hcPoisson (F.induce (Uc F L c p.1 : Set V)) (fiberLam F Λ L c p.1)
                        (fun I => f (restoreColor c p.1 (liftSet I))))) := by
        refine Finset.sum_bij (fun p _ => ⟨recolor p.1 i p.2, p.1 i⟩) ?_ ?_ ?_ ?_
        · rintro ⟨η, d⟩ hp
          simp only [S, Finset.mem_sigma, Finset.mem_filter] at hp ⊢
          rcases hp with ⟨⟨hη, hiU⟩, hd⟩
          have hd_erc : d ∈ (avail F L η i).erase c := Finset.mem_of_mem_erase hd
          have hd_av : d ∈ avail F L η i := Finset.mem_of_mem_erase hd_erc
          have hUc_eq := (Kc_Uc_kcFactor_recolor_ne_c (Λ := Λ) hiU hd_erc).2.1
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
          have hUc_eq := (Kc_Uc_kcFactor_recolor_ne_c (Λ := Λ) hiU' hb_erc).2.1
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
                (bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η') j
                      (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                        (fun I => f (restoreColor c η' (liftSet I))))) ≤
          ∑ η' ∈ Ω F L, bgWeight F Λ L c η' *
            (((1 / (2 * s)) / (Δ : ℝ)) * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2)) *
            ((Δ : ℝ) * hcDirichlet (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
              (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                (fun I => f (restoreColor c η' (liftSet I))))) := by
      have hdrop_b :
          ∑ i : V, ∑ η' ∈ (Ω F L).filter (fun η' => i ∈ Uc F L c η'),
              ∑ _b ∈ ((avail F L η' i).erase c).erase (η' i),
                (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) *
                  (bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                      hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η') j
                        (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                          (fun I => f (restoreColor c η' (liftSet I))))) ≤
            ∑ i : V, ∑ η' ∈ (Ω F L).filter (fun η' => i ∈ Uc F L c η'),
              ((1 / (2 * s)) / (Δ : ℝ)) *
                (bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
                  ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                    hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η') j
                      (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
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
        have ha1 := availCard_sub_one_pos hH η' i
        have hp_le : pInv F L η' i ≤ (1 / s) / (Δ : ℝ) := by
          rw [div_div]
          exact pInv_le_inv_sΔ hH η' i
        have hcoeff :
            ((((avail F L η' i).erase c).erase (η' i)).card : ℝ) *
                (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) ≤ (1 / (2 * s)) / (Δ : ℝ) := by
          calc
            _ ≤ ((availCard F L η' i : ℝ) - 1) *
                  (pInv F L η' i / (2 * ((availCard F L η' i : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_right hcard_le
                  (div_nonneg (pInv_nonneg F L η' i) (by linarith))
            _ = pInv F L η' i / 2 := by field_simp [ha1.ne']
            _ ≤ ((1 / s) / (Δ : ℝ)) / 2 := div_le_div_of_nonneg_right hp_le (by norm_num)
            _ = (1 / (2 * s)) / (Δ : ℝ) := by ring
        have hrhs_nn :
            0 ≤ bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
              ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η') j
                  (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                    (fun I => f (restoreColor c η' (liftSet I)))) :=
          mul_nonneg (mul_nonneg (bgWeight_nonneg hH c η') (by positivity))
            (Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg _ (fiberLam_pos hH c η') j _)
        exact mul_le_mul_of_nonneg_right hcoeff hrhs_nn
      refine hdrop_b.trans ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun η' _ => ?_
      have hpull :
          ∑ i : V,
              (if i ∈ Uc F L c η' then
                ((1 / (2 * s)) / (Δ : ℝ)) *
                  (bgWeight F Λ L c η' * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                      hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η') j
                        (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                          (fun I => f (restoreColor c η' (liftSet I)))))
              else 0) =
            bgWeight F Λ L c η' *
              (((1 / (2 * s)) / (Δ : ℝ)) * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2)) *
              ∑ i ∈ Uc F L c η',
                ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η'} => F.Adj i j.1),
                  hcSiteEnergy (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η') j
                    (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                      (fun I => f (restoreColor c η' (liftSet I)))) := by
        rw [← Finset.sum_filter]
        have hU : Finset.univ.filter (fun i => i ∈ Uc F L c η') = Uc F L c η' := by ext i; simp
        rw [hU, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (bgWeight_nonneg hH c η') (by positivity))
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      unfold hcDirichlet
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hcSiteEnergy_nonneg _ (fiberLam_pos hH c η') j _)
      have hsub : (Uc F L c η').filter (fun i => F.Adj i j.1) ⊆ F.neighborFinset j.1 := by
        intro i hi
        rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hi).2.symm
      have hnat : ((Uc F L c η').filter (fun i => F.Adj i j.1)).card ≤ Δ :=
        (Finset.card_le_card hsub).trans
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hH.hdeg j.1)
      exact_mod_cast hnat
    refine hstep2.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η' _ => ?_
    have hlamCap : ∀ u : {v // v ∈ Uc F L c η'},
        0 < fiberLam F Λ L c η' u ∧ fiberLam F Λ L c η' u ≤ Λ u.1 :=
      fun u => ⟨fiberLam_pos hH c η' u, lamTilde_le_Λcap F Λ L η' u.1⟩
    have hpois := hcDirichlet_hcPoisson_le (F.induce (Uc F L c η' : Set V))
      (fiberLam_pos hH c η') hθpos
      (fun h => hH.hHC (Uc F L c η') (fiberLam F Λ L c η') hlamCap h)
      (fun I => f (restoreColor c η' (liftSet I)))
    have hcancel :
        bgWeight F Λ L c η' *
            (((1 / (2 * s)) / (Δ : ℝ)) * (cp * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2)) *
            ((Δ : ℝ) * hcDirichlet (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
              (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                (fun I => f (restoreColor c η' (liftSet I))))) =
          bgWeight F Λ L c η' * ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
            hcDirichlet (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
              (hcPoisson (F.induce (Uc F L c η' : Set V)) (fiberLam F Λ L c η')
                (fun I => f (restoreColor c η' (liftSet I)))) := by
      field_simp [hΔpos.ne']
    rw [hcancel]
    calc
      bgWeight F Λ L c η' * ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
          hcDirichlet _ _ (hcPoisson _ _ _)
          ≤ bgWeight F Λ L c η' * ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / ((s * (Δ : ℝ)) - 1) ^ 2) *
              ((1 / (θ) ^ 2) * hcDirichlet _ _ _) :=
            mul_le_mul_of_nonneg_left hpois
              (mul_nonneg (bgWeight_nonneg hH c η') (by positivity))
      _ = ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2)) *
            (bgWeight F Λ L c η' * hcDirichlet _ _ _) := by
          have hs1 : (s * (Δ : ℝ)) - 1 ≠ 0 := by linarith
          field_simp [hs1, hθpos.ne']
  -- Combine with Step 1's fiber energy compression and sum over `c ∈ colorUniv L`
  have hDnn : 0 ≤ finInner (Ω F L) f (Lop F L f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg (Ω F L) _
  have hconst_C2 :
      2 * ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2)) ≤
        liftC2 s cp / ((θ) ^ 2 * (Δ : ℝ) ^ 2) := by
    have hhalf : s * (Δ : ℝ) / 2 ≤ (s * (Δ : ℝ)) - 1 := hH.half_le
    have hhalf_pos : 0 < s * (Δ : ℝ) / 2 := by positivity
    have hsq : (s * (Δ : ℝ) / 2) ^ 2 ≤ ((s * (Δ : ℝ)) - 1) ^ 2 :=
      pow_le_pow_left₀ hhalf_pos.le hhalf 2
    have hθ2 : 0 < (θ) ^ 2 := sq_pos_of_pos hθpos
    have hnum_nn : 0 ≤ cp / s * Real.exp (6 / s : ℝ) := by positivity
    have hstep1 :
        2 * ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2)) ≤
          (cp / s * Real.exp (6 / s : ℝ)) / ((s * (Δ : ℝ) / 2) ^ 2 * (θ) ^ 2) := by
      have hmul :
          2 * ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2)) =
            (cp / s * Real.exp (6 / s : ℝ)) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2) := by
        field_simp
      rw [hmul]
      refine div_le_div_of_nonneg_left hnum_nn (by positivity) ?_
      exact mul_le_mul_of_nonneg_right hsq hθ2.le
    have hstep2 :
        (cp / s * Real.exp (6 / s : ℝ)) / ((s * (Δ : ℝ) / 2) ^ 2 * (θ) ^ 2) =
          liftC2 s cp / ((θ) ^ 2 * (Δ : ℝ) ^ 2) := by
      unfold liftC2
      field_simp
      ring
    rw [hstep2] at hstep1
    exact hstep1
  calc
    (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
        ∑ d ∈ ((avail F L η i).erase c).erase (η i),
          bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
            (fiberMean F Λ L c f (recolor η i d) -
              hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2) /
      ((Ω F L).card : ℝ)
        ≤ (∑ c ∈ colorUniv L,
            ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2)) *
              ∑ σ ∈ Ω F L, ∑ i ∈ Kc c σ, ∑ b ∈ (avail F L σ i).erase c,
                pInv F L σ i * (f σ - f (recolor σ i b)) ^ 2) / ((Ω F L).card : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => ?_) (Nat.cast_nonneg _)
          exact (hper_c c).trans
            (mul_le_mul_of_nonneg_left (step1_fiber_energy_compression hH f c)
              (by positivity))
    _ = ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2)) *
          ∑ c ∈ colorUniv L, finInner (Ω F L) f (Lc F L c f) := by
          rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun c _ => (card_mul_finInner_Lc_eq F L c f).symm
    _ = ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2)) *
          (2 * finInner (Ω F L) f (Lop F L f)) := by
          congr 1
          rw [← finInner_sum_right,
            finInner_congr_right (Ω F L) (fun σ hσ => sum_Lc_eq_two_Lop F L f σ hσ),
            finInner_smul_right]
    _ = (2 * ((cp / (2 * s)) * Real.exp (6 / s : ℝ) / (((s * (Δ : ℝ)) - 1) ^ 2 * (θ) ^ 2))) *
          finInner (Ω F L) f (Lop F L f) := by ring
    _ ≤ (liftC2 s cp / ((θ) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f) :=
          mul_le_mul_of_nonneg_right hconst_C2 hDnn

/-- **Step 4 (Variance sensitivity, eq. (eq:lift-var))**:
`∑_c V_c(f - f_c) ≤ (4 D + 11 Θ(f)) / (θ Δ) + (C_2 / (θ² Δ²)) D`. -/
lemma step4_variance_sensitivity {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ) (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L,
      Vc F L c (fun σ => f σ - liftFc F Λ L f c σ) (fun σ => f σ - liftFc F Λ L f c σ) ≤
      (liftKd s * finInner (Ω F L) f (Lop F L f) + liftKo s * Theta F L f) / (θ * (Δ : ℝ)) +
      (liftC2 s cp / ((θ) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f) := by
  have hVc_eq : ∀ c : C,
      Vc F L c (fun σ => f σ - liftFc F Λ L f c σ) (fun σ => f σ - liftFc F Λ L f c σ) =
        (∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c),
          (1 - pInv F L σ i) *
            CovMinusC F L i c (fun τ => f τ - liftFc F Λ L f c τ)
              (fun τ => f τ - liftFc F Λ L f c τ) σ) / ((Ω F L).card : ℝ) := by
    intro c
    unfold Vc finE
    rw [← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  calc
    ∑ c ∈ colorUniv L,
        Vc F L c (fun σ => f σ - liftFc F Λ L f c σ) (fun σ => f σ - liftFc F Λ L f c σ)
        = (∑ c ∈ colorUniv L, ∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c),
            (1 - pInv F L σ i) *
              CovMinusC F L i c (fun τ => f τ - liftFc F Λ L f c τ)
                (fun τ => f τ - liftFc F Λ L f c τ) σ) / ((Ω F L).card : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun c _ => hVc_eq c
    _ ≤ (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              (hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                  (fun I => f (restoreColor c η (liftSet I)) -
                    f (restoreColor c (recolor η i d) (liftSet I))) +
                (fiberMean F Λ L c f (recolor η i d) -
                  hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                    (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2)) /
        ((Ω F L).card : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun c _ => step4_var_couple hH f c) (Nat.cast_nonneg _)
    _ = (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              hcVar (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I)) -
                  f (restoreColor c (recolor η i d) (liftSet I)))) / ((Ω F L).card : ℝ) +
        (∑ c ∈ colorUniv L, ∑ i : V, ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η),
          ∑ d ∈ ((avail F L η i).erase c).erase (η i),
            bgWeight F Λ L c η * (pInv F L η i / (2 * ((availCard F L η i : ℝ) - 1))) *
              (fiberMean F Λ L c f (recolor η i d) -
                hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                  (fun I => f (restoreColor c (recolor η i d) (liftSet I)))) ^ 2) /
          ((Ω F L).card : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_div]
    _ ≤ (liftKd s * finInner (Ω F L) f (Lop F L f) + liftKo s * Theta F L f) / (θ * (Δ : ℝ)) +
        (liftC2 s cp / ((θ) ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f) :=
          add_le_add (step4_term1 hH f) (step4_term2 hH f)

end LiftProperties

end ColoringTriangleFree
