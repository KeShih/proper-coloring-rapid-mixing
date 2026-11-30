import ColoringTriangleFree.LiftStep1

/-!
# Capped ghost-colour lift with general caps: Step 3 (bad-vertex mean energy)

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

/-- Exact conditional-measure formula for `m_{η^{i ← c}}` in terms of `B_i(η)`. -/
lemma fiberMean_recolor_c {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ)
    (f : (V → C) → ℝ) {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η) :
    let H := F.induce (Uc F L c η : Set V)
    let lam := fiberLam F Λ L c η
    let iv : {v // v ∈ Uc F L c η} := ⟨i, hi⟩
    let Bi := (indepSets H).filter (fun I => iv ∉ I ∧ hcUnblocked H I iv)
    let νBi := ∑ I ∈ Bi, hcProb H lam I
    0 < νBi ∧
    fiberMean F Λ L c f (recolor η i c) =
      (∑ I ∈ Bi, hcProb H lam I * f (restoreColor c η (liftSet (insert iv I)))) / νBi := by
  intro H lam iv Bi νBi
  have hlamPos : ∀ u, 0 < lam u := fiberLam_pos hH c η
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
      fiberLam F Λ L c η0 u = lamTilde F Λ L η u.1 := by
    intro u
    have hu : u.1 ∈ (Uc F L c η).filter (fun w => w ≠ i ∧ ¬ F.Adj i w) := hUc0 ▸ u.2
    rw [Finset.mem_filter] at hu
    have hav := availCard_recolor_nonadj L hu.2.2 η c
    unfold fiberLam lamTilde
    rw [hav]
  have hsum_bij_gen : ∀ Φ : Finset V → ℝ,
      ∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
          hcWeight (fiberLam F Λ L c η0) I0 * Φ (liftSet I0) =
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
      have hw1 : hcWeight (fiberLam F Λ L c η0) I0 = ∏ v ∈ liftSet I0, lamTilde F Λ L η v := by
        unfold hcWeight liftSet
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun u _ => hlam0_eq u
      have hw2 : hcWeight lam (pullSet (Uc F L c η) (liftSet I0)) =
          ∏ v ∈ liftSet I0, lamTilde F Λ L η v := by
        have h1 : ∏ v ∈ liftSet (pullSet (Uc F L c η) (liftSet I0)), lamTilde F Λ L η v =
            hcWeight lam (pullSet (Uc F L c η) (liftSet I0)) := by
          unfold liftSet hcWeight; rw [Finset.prod_map]; rfl
        rw [← h1, hlift]
      rw [hw1, hw2]
  have hZ0 : hcZ (F.induce (Uc F L c η0 : Set V)) (fiberLam F Λ L c η0) = hcZ H lam * νBi := by
    have h1 := hsum_bij_gen (fun _ => 1)
    simp only [mul_one] at h1
    change (∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
      hcWeight (fiberLam F Λ L c η0) I0) = hcZ H lam * νBi
    rw [h1]
    dsimp only [νBi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold hcProb
    rw [mul_div_cancel₀ _ hZpos.ne']
  have hnum :
      ∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
          hcWeight (fiberLam F Λ L c η0) I0 * f (restoreColor c η0 (liftSet I0)) =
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
          hcProb (F.induce (Uc F L c η0 : Set V)) (fiberLam F Λ L c η0) I0 *
            f (restoreColor c η0 (liftSet I0)) =
        (∑ I0 ∈ indepSets (F.induce (Uc F L c η0 : Set V)),
          hcWeight (fiberLam F Λ L c η0) I0 * f (restoreColor c η0 (liftSet I0))) /
          hcZ (F.induce (Uc F L c η0 : Set V)) (fiberLam F Λ L c η0) := by
    unfold hcProb
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  rw [hprob_sum, hnum, hZ0]
  field_simp [hZpos.ne', hνpos.ne']

/-- Pointwise fiber estimate for Step 3 at a bad site `i ∈ U_c(η) ∩ B(η)`. -/
lemma step3_fiber_pointwise {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ)
    (f : (V → C) → ℝ) {c : C} {η : V → C} {i : V} (hi : i ∈ Uc F L c η)
    (hbad : (availCard F L η i : ℝ) < (1 + 1 / Λ i)) :
    let H := F.induce (Uc F L c η : Set V)
    let lam := fiberLam F Λ L c η
    let iv : {v // v ∈ Uc F L c η} := ⟨i, hi⟩
    let g : Finset {v // v ∈ Uc F L c η} → ℝ := fun I => f (restoreColor c η (liftSet I))
    let Bi := (indepSets H).filter (fun I => iv ∉ I ∧ hcUnblocked H I iv)
    let νBi := ∑ I ∈ Bi, hcProb H lam I
    let Ti := Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j)
    (νBi / ((availCard F L η i : ℝ) - 1)) *
        (fiberMean F Λ L c f (recolor η i c) - fiberMean F Λ L c f η) ^ 2 ≤
      liftK1 s cm * hcSiteEnergy H lam iv g +
        ((4 * cp) / ((availCard F L η i : ℝ) - 1)) *
          ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g) := by
  intro H lam iv g Bi νBi Ti
  have hlamPos : ∀ u, 0 < lam u := fiberLam_pos hH c η
  have ⟨hνpos, hm0⟩ := fiberMean_recolor_c hH f hi
  have ha1_pos : 0 < (availCard F L η i : ℝ) - 1 := availCard_sub_one_pos hH η i
  set m0 := fiberMean F Λ L c f (recolor η i c)
  set m := hcE H lam g
  set m_cond := (∑ I ∈ Bi, hcProb H lam I * g I) / νBi
  have hsplit_sq : (m0 - m) ^ 2 ≤ 2 * (m0 - m_cond) ^ 2 + 2 * (m_cond - m) ^ 2 := by
    nlinarith [sq_nonneg ((m0 - m_cond) - (m_cond - m))]
  have hterm1 :
      (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m0 - m_cond) ^ 2) ≤
        liftK1 s cm * hcSiteEnergy H lam iv g := by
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
    have hlam_iv : lam iv = Λ i := lamTilde_eq_Λcap_of_bad hH η i hbad
    have hΔpos : (0 : ℝ) < (Δ : ℝ) := hH.Δpos
    have hΛlo : cm / (Δ : ℝ) ≤ lam iv := by
      rw [hlam_iv]; exact (hH.hΛlo i)
    have hconst : 2 / (((availCard F L η i : ℝ) - 1) * hcBirthProb lam iv) ≤ liftK1 s cm := by
      have hb_pos : 0 < hcBirthProb lam iv := hcBirthProb_pos hlamPos iv
      have hinv_b : 1 / hcBirthProb lam iv ≤ 1 + (Δ : ℝ) / cm := by
        unfold hcBirthProb
        have hlam_pos : 0 < lam iv := hlamPos iv
        have h1 : 1 / (lam iv / (1 + lam iv)) = 1 + 1 / lam iv := by
          field_simp [hlam_pos.ne']
          ring
        rw [h1]
        have h2 : 1 / lam iv ≤ (Δ : ℝ) / cm := by
          rw [div_le_div_iff₀ hlam_pos hH.hcm]
          have := mul_le_mul_of_nonneg_right hΛlo hΔpos.le
          rw [div_mul_cancel₀ _ hΔpos.ne'] at this
          linarith
        linarith
      have ha_lo : (s * (Δ : ℝ)) - 1 ≤ (availCard F L η i : ℝ) - 1 := by
        linarith [availCard_ge_sΔ hH η i]
      have hstep : 2 * (1 / hcBirthProb lam iv) ≤
          liftK1 s cm * ((availCard F L η i : ℝ) - 1) := by
        have hs := hH.hs
        have hcm := hH.hcm
        have hK1nn : 0 ≤ liftK1 s cm := (liftK1_pos hs hcm).le
        have hK1 : 2 * (1 + (Δ : ℝ) / cm) ≤ liftK1 s cm * (s * (Δ : ℝ) / 2) := by
          have hexp : liftK1 s cm * (s * (Δ : ℝ) / 2) = s * (Δ : ℝ) + 2 * ((Δ : ℝ) / cm) := by
            unfold liftK1
            field_simp
            ring
          rw [hexp]
          linarith [hH.hsΔ]
        calc
          2 * (1 / hcBirthProb lam iv) ≤ 2 * (1 + (Δ : ℝ) / cm) := by linarith
          _ ≤ liftK1 s cm * (s * (Δ : ℝ) / 2) := hK1
          _ ≤ liftK1 s cm * ((availCard F L η i : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left (by linarith [hH.half_le]) hK1nn
      rw [div_le_iff₀ (mul_pos ha1_pos hb_pos)]
      have h3 := mul_le_mul_of_nonneg_right hstep hb_pos.le
      rw [mul_assoc, one_div_mul_cancel hb_pos.ne', mul_one] at h3
      linarith [mul_assoc (liftK1 s cm) ((availCard F L η i : ℝ) - 1) (hcBirthProb lam iv)]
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
      _ ≤ liftK1 s cm * hcSiteEnergy H lam iv g :=
          mul_le_mul_of_nonneg_right hconst (hcSiteEnergy_nonneg H hlamPos iv g)
  have hterm2 :
      (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m_cond - m) ^ 2) ≤
        ((4 * cp) / ((availCard F L η i : ℝ) - 1)) *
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
    have hEw : νBi * hcDirichlet H lam w ≤ 2 * cp := by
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
            _ ≤ Δ + 1 := Nat.add_le_add_right (hH.hdeg i) 1
        exact_mod_cast hnat
      have hΔpos : (0 : ℝ) < (Δ : ℝ) := hH.Δpos
      have hcp := hH.hcp
      have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hH.Δnat
      calc
        ∑ j ∈ Ti, νBi * hcSiteEnergy H lam j w
            ≤ ∑ j ∈ Ti, hcBirthProb lam j := Finset.sum_le_sum hsite_le
        _ ≤ ∑ _j ∈ Ti, (cp / (Δ : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact (hcBirthProb_le_self hlamPos j).trans
                ((lamTilde_le_Λcap F Λ L η j.1).trans (hH.hΛhi j.1))
        _ = (Ti.card : ℝ) * (cp / (Δ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Δ : ℝ) + 1) * (cp / (Δ : ℝ)) := mul_le_mul_of_nonneg_right hTi_card (by positivity)
        _ ≤ 2 * cp := by
              rw [← mul_div_assoc, div_le_iff₀ hΔpos]
              nlinarith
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
            ((2 * cp) * ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hEw hEh_nn
      _ = ((4 * cp) / ((availCard F L η i : ℝ) - 1)) *
            ∑ j ∈ Ti, hcSiteEnergy H lam j (hcPoisson H lam g) := by ring
  have hcomb :
      (νBi / ((availCard F L η i : ℝ) - 1)) * (m0 - m) ^ 2 ≤
        (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m0 - m_cond) ^ 2) +
          (νBi / ((availCard F L η i : ℝ) - 1)) * (2 * (m_cond - m) ^ 2) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hsplit_sq (div_nonneg hνpos.le ha1_pos.le)
  exact hcomb.trans (add_le_add hterm1 hterm2)

/-- Reindexing lemma for Step 3 at a fixed site `i` and color `c`. -/
lemma step3_bad_reindexing {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ)
    (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < (1 + 1 / Λ v))] (c : C) (i : V) :
    ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < (1 + 1 / Λ i)),
        (1 - pInv F L σ i) *
          (liftFc F Λ L f c σ - EvMinusC F L i c (liftFc F Λ L f c) σ) ^ 2 ≤
      ∑ η ∈ (Ω F L).filter (fun η => i ∈ Uc F L c η ∧ (availCard F L η i : ℝ) < (1 + 1 / Λ i)),
        bgWeight F Λ L c η *
          ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
              (fun I => avoidsClosedNbhd F i (liftSet I)),
              hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I) /
            ((availCard F L η i : ℝ) - 1)) *
          (fiberMean F Λ L c f (recolor η i c) - fiberMean F Λ L c f η) ^ 2 := by
  have hpt :
      ∀ σ ∈ (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < (1 + 1 / Λ i)),
        (1 - pInv F L σ i) *
          (liftFc F Λ L f c σ - EvMinusC F L i c (liftFc F Λ L f c) σ) ^ 2 ≤
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
          ∑ b ∈ (avail F L σ i).erase c,
            (fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
              (fiberMean F Λ L c f η' - fiberMean F Λ L c f (recolor η' i b)) ^ 2 := by
    intro σ hσf
    rw [Finset.mem_filter] at hσf
    rcases hσf with ⟨hσ, hσi, _⟩
    have ha1_pos := availCard_sub_one_pos hH σ i
    have hmemc : c ∈ avail F L σ i := hσi ▸ self_mem_avail hσ i
    have hcard_erase : (((avail F L σ i).erase c).card : ℝ) = (availCard F L σ i : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hmemc]
      have hpos : 1 ≤ availCard F L σ i := availCard_pos hσ i
      change ((availCard F L σ i - 1 : ℕ) : ℝ) = (availCard F L σ i : ℝ) - 1
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [liftFc_sub_EvMinusC hH f hσ hσi, mul_pow]
    let T := (((Kc c σ).erase i).powerset.sigma (fun J' => replaceSet F L c σ J')).sigma
      (fun _ => (avail F L σ i).erase c)
    have hsum1 : ∑ p ∈ T, fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1.1 /
        ((availCard F L σ i : ℝ) - 1) = 1 := by
      dsimp only [T]
      rw [Finset.sum_sigma, Finset.sum_sigma]
      have hinner : ∀ J' ∈ ((Kc c σ).erase i).powerset, ∀ η' ∈ replaceSet F L c σ J',
          ∑ _b ∈ (avail F L σ i).erase c,
            fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1) =
          fwdProbOn F Λ L σ ((Kc c σ).erase i) J' := by
        intro J' _ η' _
        rw [Finset.sum_const, nsmul_eq_mul, hcard_erase, mul_div_cancel₀ _ ha1_pos.ne']
      calc
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            ∑ _b ∈ (avail F L σ i).erase c,
              fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)
            = ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ _η' ∈ replaceSet F L c σ J',
                fwdProbOn F Λ L σ ((Kc c σ).erase i) J' :=
              Finset.sum_congr rfl fun J' hJ' => Finset.sum_congr rfl fun η' hη' =>
                hinner J' hJ' η' hη'
        _ = 1 := sum_fwdProbOn_eq_one hH hσ (Finset.erase_subset i (Kc c σ))
    have hjens := sq_sum_mul_le_sum_mul_sq T
      (w := fun p => fwdProbOn F Λ L σ ((Kc c σ).erase i) p.1.1 / ((availCard F L σ i : ℝ) - 1))
      (x := fun p => fiberMean F Λ L c f p.1.2 - fiberMean F Λ L c f (recolor p.1.2 i p.2))
      (fun p _ => div_nonneg (fwdProbOn_nonneg hH σ _ p.1.1) ha1_pos.le) hsum1
    dsimp only [T] at hjens
    rw [Finset.sum_sigma, Finset.sum_sigma, Finset.sum_sigma, Finset.sum_sigma] at hjens
    have hcoeff_nn : 0 ≤ (1 - pInv F L σ i) * (1 - alphaProb F Λ L σ i) ^ 2 := by
      have hp1 : pInv F L σ i ≤ 1 := pInv_le_one hσ i
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hcoeff_le : (1 - pInv F L σ i) * (1 - alphaProb F Λ L σ i) ^ 2 ≤ 1 := by
      have hp0 : 0 ≤ pInv F L σ i := pInv_nonneg F L σ i
      have hα0 : 0 ≤ alphaProb F Λ L σ i := (alphaProb_pos hH σ i).le
      have hα1 : alphaProb F Λ L σ i ≤ 1 := alphaProb_le_one F Λ L σ i
      have hsq1 : (1 - alphaProb F Λ L σ i) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hsum_nn :
        0 ≤ ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
          ∑ b ∈ (avail F L σ i).erase c,
            (fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
              (fiberMean F Λ L c f η' - fiberMean F Λ L c f (recolor η' i b)) ^ 2 :=
      Finset.sum_nonneg fun J' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (div_nonneg (fwdProbOn_nonneg hH σ _ J') ha1_pos.le) (sq_nonneg _)
    calc
      (1 - pInv F L σ i) * ((1 - alphaProb F Λ L σ i) ^ 2 *
          (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            ∑ b ∈ (avail F L σ i).erase c,
              (fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
                (fiberMean F Λ L c f η' - fiberMean F Λ L c f (recolor η' i b))) ^ 2)
          = ((1 - pInv F L σ i) * (1 - alphaProb F Λ L σ i) ^ 2) *
              (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
                ∑ b ∈ (avail F L σ i).erase c,
                  (fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
                    (fiberMean F Λ L c f η' - fiberMean F Λ L c f (recolor η' i b))) ^ 2 := by ring
      _ ≤ 1 * (∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
            ∑ b ∈ (avail F L σ i).erase c,
              (fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
                (fiberMean F Λ L c f η' - fiberMean F Λ L c f (recolor η' i b)) ^ 2) :=
          mul_le_mul hcoeff_le hjens (sq_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (Finset.sum_le_sum hpt).trans_eq ?_
  -- Exact bijection between `(σ, J', η', b)` and `(η, I)`
  let Aσ := (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < (1 + 1 / Λ i))
  let S₁ := ((Aσ.sigma (fun σ => ((Kc c σ).erase i).powerset)).sigma
    (fun p => replaceSet F L c p.1 p.2)).sigma (fun q => (avail F L q.1.1 i).erase c)
  let Aη := (Ω F L).filter (fun η => i ∈ Uc F L c η ∧ (availCard F L η i : ℝ) < (1 + 1 / Λ i))
  let S₂ := Aη.sigma (fun η =>
    (indepSets (F.induce (Uc F L c η : Set V))).filter (fun I => avoidsClosedNbhd F i (liftSet I)))
  have hbij :
      ∑ p ∈ S₁,
          (fwdProbOn F Λ L p.1.1.1 ((Kc c p.1.1.1).erase i) p.1.1.2 /
              ((availCard F L p.1.1.1 i : ℝ) - 1)) *
            (fiberMean F Λ L c f p.1.2 - fiberMean F Λ L c f (recolor p.1.2 i p.2)) ^ 2 =
        ∑ q ∈ S₂,
          (jointWeight F Λ L c q.1 q.2 / ((availCard F L q.1 i : ℝ) - 1)) *
            (fiberMean F Λ L c f (recolor q.1 i c) - fiberMean F Λ L c f q.1) ^ 2 := by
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
          fwdProbOn F Λ L σ ((Kc c σ).erase i) J' =
            jointWeight F Λ L c η (pullSet (Uc F L c η) J') := by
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
      rw [hη'back, hcard_ηi, hwt]
  have hS1 :
      ∑ p ∈ S₁,
          (fwdProbOn F Λ L p.1.1.1 ((Kc c p.1.1.1).erase i) p.1.1.2 /
              ((availCard F L p.1.1.1 i : ℝ) - 1)) *
            (fiberMean F Λ L c f p.1.2 - fiberMean F Λ L c f (recolor p.1.2 i p.2)) ^ 2 =
        ∑ σ ∈ Aσ, ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
          ∑ b ∈ (avail F L σ i).erase c,
            (fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
              (fiberMean F Λ L c f η' - fiberMean F Λ L c f (recolor η' i b)) ^ 2 := by
    dsimp only [S₁]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  have hS2 :
      ∑ q ∈ S₂,
          (jointWeight F Λ L c q.1 q.2 / ((availCard F L q.1 i : ℝ) - 1)) *
            (fiberMean F Λ L c f (recolor q.1 i c) - fiberMean F Λ L c f q.1) ^ 2 =
        ∑ η ∈ Aη,
          bgWeight F Λ L c η *
            ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                (fun I => avoidsClosedNbhd F i (liftSet I)),
                hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I) /
              ((availCard F L η i : ℝ) - 1)) *
            (fiberMean F Λ L c f (recolor η i c) - fiberMean F Λ L c f η) ^ 2 := by
    dsimp only [S₂]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hpull :
        ∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
            (fun I => avoidsClosedNbhd F i (liftSet I)), jointWeight F Λ L c η I =
          bgWeight F Λ L c η *
            ∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
              (fun I => avoidsClosedNbhd F i (liftSet I)),
              hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun I _ => jointWeight_eq_bgWeight_mul_hcProb hH c η I
    rw [hpull]
    ring
  rw [← hS1, hbij, hS2]

/-- **Step 3 (Bad-vertex mean energy, eq. (eq:lift-bad))**:
`∑_c M_c^{bad}(f_c, f_c) ≤ (C_bad(s, c₋, c₊) / θ²) * ⟨f, L f⟩`. -/
lemma step3_bad_mean_energy {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ)
    (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < (1 + 1 / Λ v))] :
    ∑ c ∈ colorUniv L,
      McPred F L (fun σ v => (availCard F L σ v : ℝ) < (1 + 1 / Λ v)) c
        (liftFc F Λ L f c) (liftFc F Λ L f c) ≤
      (liftCbad s cm cp / (θ) ^ 2) * finInner (Ω F L) f (Lop F L f) := by
  have hθpos : 0 < θ := hH.hθ
  have hθle : θ ≤ 1 := hH.hθ1
  have hs := hH.hs
  have hcp := hH.hcp
  have hK1pos : 0 < liftK1 s cm := liftK1_pos hH.hs hH.hcm
  have hK3pos : 0 < liftK3 s cp := liftK3_pos hH.hs hH.hcp
  have hper_c : ∀ c : C,
      McPred F L (fun σ v => (availCard F L σ v : ℝ) < (1 + 1 / Λ v)) c
          (liftFc F Λ L f c) (liftFc F Λ L f c) ≤
        (liftK1 s cm + liftK3 s cp / (θ) ^ 2) * finInner (Ω F L) f (Lc F L c f) := by
    intro c
    have hsum_unnorm :
        ∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < (1 + 1 / Λ i)),
            (1 - pInv F L σ i) *
              (liftFc F Λ L f c σ - EvMinusC F L i c (liftFc F Λ L f c) σ) ^ 2 ≤
          (liftK1 s cm + liftK3 s cp / (θ) ^ 2) *
            ∑ η ∈ Ω F L, bgWeight F Λ L c η *
              hcDirichlet (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
                (fun I => f (restoreColor c η (liftSet I))) := by
      have hreind := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        step3_bad_reindexing hH f c i
      refine hreind.trans ?_
      -- Swap `∑ i` and `∑ η`
      have hswap :
          ∑ i : V, ∑ η ∈ (Ω F L).filter
              (fun η => i ∈ Uc F L c η ∧ (availCard F L η i : ℝ) < (1 + 1 / Λ i)),
              bgWeight F Λ L c η *
                ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                    (fun I => avoidsClosedNbhd F i (liftSet I)),
                    hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I) /
                  ((availCard F L η i : ℝ) - 1)) *
                (fiberMean F Λ L c f (recolor η i c) - fiberMean F Λ L c f η) ^ 2 =
          ∑ η ∈ Ω F L, bgWeight F Λ L c η *
            ∑ iv : {v // v ∈ Uc F L c η},
              if (availCard F L η iv.1 : ℝ) < (1 + 1 / Λ iv.1) then
                ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                    (fun I => iv ∉ I ∧ hcUnblocked (F.induce (Uc F L c η : Set V)) I iv),
                    hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I) /
                  ((availCard F L η iv.1 : ℝ) - 1)) *
                (fiberMean F Λ L c f (recolor η iv.1 c) - fiberMean F Λ L c f η) ^ 2
              else 0 := by
        conv_lhs => arg 2; ext i; rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.mul_sum]
        have h1 :
            ∑ i : V,
              (if i ∈ Uc F L c η ∧ (availCard F L η i : ℝ) < (1 + 1 / Λ i) then
                bgWeight F Λ L c η *
                  ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                      (fun I => avoidsClosedNbhd F i (liftSet I)),
                      hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I) /
                    ((availCard F L η i : ℝ) - 1)) *
                  (fiberMean F Λ L c f (recolor η i c) - fiberMean F Λ L c f η) ^ 2
              else 0) =
            ∑ i ∈ Uc F L c η,
              if (availCard F L η i : ℝ) < (1 + 1 / Λ i) then
                bgWeight F Λ L c η *
                  ((∑ I ∈ (indepSets (F.induce (Uc F L c η : Set V))).filter
                      (fun I => avoidsClosedNbhd F i (liftSet I)),
                      hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I) /
                    ((availCard F L η i : ℝ) - 1)) *
                  (fiberMean F Λ L c f (recolor η i c) - fiberMean F Λ L c f η) ^ 2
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
            refine congrArg (fun S => bgWeight F Λ L c η * (S / ((availCard F L η iv.1 : ℝ) - 1)) *
              (fiberMean F Λ L c f (recolor η iv.1 c) - fiberMean F Λ L c f η) ^ 2) ?_
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext I
            simp only [Finset.mem_filter, avoidsClosedNbhd_iff_unblocked iv.2, Subtype.coe_eta]
          · simp
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun η _ => ?_
      have hWnn : 0 ≤ bgWeight F Λ L c η := bgWeight_nonneg hH c η
      let H := F.induce (Uc F L c η : Set V)
      let lam := fiberLam F Λ L c η
      let g : Finset {v // v ∈ Uc F L c η} → ℝ := fun I => f (restoreColor c η (liftSet I))
      have hlamPos : ∀ u, 0 < lam u := fiberLam_pos hH c η
      have hlamCap : ∀ u, 0 < lam u ∧ lam u ≤ Λ u.1 :=
        fun u => ⟨hlamPos u, lamTilde_le_Λcap F Λ L η u.1⟩
      have hfiber_sum :
          ∑ iv : {v // v ∈ Uc F L c η},
              (if (availCard F L η iv.1 : ℝ) < (1 + 1 / Λ iv.1) then
                ((∑ I ∈ (indepSets H).filter (fun I => iv ∉ I ∧ hcUnblocked H I iv),
                    hcProb H lam I) / ((availCard F L η iv.1 : ℝ) - 1)) *
                  (fiberMean F Λ L c f (recolor η iv.1 c) - fiberMean F Λ L c f η) ^ 2
              else 0) ≤
            (liftK1 s cm + liftK3 s cp / (θ) ^ 2) * hcDirichlet H lam g := by
        have hstep_pt :
            ∑ iv : {v // v ∈ Uc F L c η},
                (if (availCard F L η iv.1 : ℝ) < (1 + 1 / Λ iv.1) then
                  ((∑ I ∈ (indepSets H).filter (fun I => iv ∉ I ∧ hcUnblocked H I iv),
                      hcProb H lam I) / ((availCard F L η iv.1 : ℝ) - 1)) *
                    (fiberMean F Λ L c f (recolor η iv.1 c) - fiberMean F Λ L c f η) ^ 2
                else 0) ≤
              ∑ iv : {v // v ∈ Uc F L c η},
                (liftK1 s cm * hcSiteEnergy H lam iv g +
                  ((4 * cp) / ((s * (Δ : ℝ)) - 1)) *
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j),
                      hcSiteEnergy H lam j (hcPoisson H lam g)) := by
          refine Finset.sum_le_sum fun iv _ => ?_
          have hden_pos : 0 < (s * (Δ : ℝ)) - 1 := hH.sub_one_pos
          split_ifs with hbad
          · have hpt := step3_fiber_pointwise hH f iv.2 hbad
            refine hpt.trans (add_le_add le_rfl ?_)
            have ha_ge : (s * (Δ : ℝ)) - 1 ≤ (availCard F L η iv.1 : ℝ) - 1 := by
              linarith [availCard_ge_sΔ hH η iv.1]
            have hfrac : (4 * cp) / ((availCard F L η iv.1 : ℝ) - 1) ≤
                (4 * cp) / ((s * (Δ : ℝ)) - 1) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos ha_ge
            exact mul_le_mul_of_nonneg_right hfrac
              (Finset.sum_nonneg fun j _ => hcSiteEnergy_nonneg H hlamPos j _)
          · refine add_nonneg (mul_nonneg hK1pos.le (hcSiteEnergy_nonneg H hlamPos iv g))
              (mul_nonneg (div_nonneg (by positivity) hden_pos.le)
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
              _ ≤ Δ + 1 := Nat.add_le_add_right (hH.hdeg j.1) 1
          exact_mod_cast hnat
        have hconst55 : ((4 * cp) / ((s * (Δ : ℝ)) - 1)) * ((Δ : ℝ) + 1) ≤ liftK3 s cp := by
          have hden : 0 < (s * (Δ : ℝ)) - 1 := hH.sub_one_pos
          have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hH.Δnat
          rw [div_mul_eq_mul_div, div_le_iff₀ hden]
          have hexp : liftK3 s cp * (s * (Δ : ℝ) / 2) = 8 * cp * (Δ : ℝ) := by
            unfold liftK3
            field_simp
            ring
          have hmono : liftK3 s cp * (s * (Δ : ℝ) / 2) ≤ liftK3 s cp * (s * (Δ : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hH.half_le hK3pos.le
          have h4 : 4 * cp * ((Δ : ℝ) + 1) ≤ 8 * cp * (Δ : ℝ) := by nlinarith
          linarith
        have hpois := hcDirichlet_hcPoisson_le H hlamPos hθpos
          (fun h => hH.hHC (Uc F L c η) lam hlamCap h) g
        have hden : 0 < (s * (Δ : ℝ)) - 1 := hH.sub_one_pos
        calc
          _ ≤ ∑ iv : {v // v ∈ Uc F L c η},
                (liftK1 s cm * hcSiteEnergy H lam iv g +
                  ((4 * cp) / ((s * (Δ : ℝ)) - 1)) *
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j),
                      hcSiteEnergy H lam j (hcPoisson H lam g)) := hstep_pt
          _ = liftK1 s cm * hcDirichlet H lam g +
                ((4 * cp) / ((s * (Δ : ℝ)) - 1)) *
                  ∑ iv : {v // v ∈ Uc F L c η},
                    ∑ j ∈ Finset.univ.filter (fun j : {v // v ∈ Uc F L c η} => j = iv ∨ H.Adj iv j),
                      hcSiteEnergy H lam j (hcPoisson H lam g) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                rfl
          _ ≤ liftK1 s cm * hcDirichlet H lam g +
                ((4 * cp) / ((s * (Δ : ℝ)) - 1)) * (((Δ : ℝ) + 1) * hcDirichlet H lam (hcPoisson H lam g)) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_deg (by positivity))
          _ = liftK1 s cm * hcDirichlet H lam g +
                (((4 * cp) / ((s * (Δ : ℝ)) - 1)) * ((Δ : ℝ) + 1)) * hcDirichlet H lam (hcPoisson H lam g) := by
                ring
          _ ≤ liftK1 s cm * hcDirichlet H lam g + liftK3 s cp * hcDirichlet H lam (hcPoisson H lam g) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst55
                  (hcDirichlet_nonneg H hlamPos _))
          _ ≤ liftK1 s cm * hcDirichlet H lam g + liftK3 s cp * ((1 / (θ) ^ 2) * hcDirichlet H lam g) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hpois hK3pos.le)
          _ = (liftK1 s cm + liftK3 s cp / (θ) ^ 2) * hcDirichlet H lam g := by ring
      calc
        bgWeight F Λ L c η * _ ≤ bgWeight F Λ L c η * ((liftK1 s cm + liftK3 s cp / (θ) ^ 2) * hcDirichlet H lam g) :=
          mul_le_mul_of_nonneg_left hfiber_sum hWnn
        _ = (liftK1 s cm + liftK3 s cp / (θ) ^ 2) * (bgWeight F Λ L c η * hcDirichlet H lam g) := by ring
    have hcomp := step1_fiber_energy_compression hH f c
    have hcomb := hsum_unnorm.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))
    rw [card_mul_finInner_Lc_eq]
    unfold McPred finE
    rw [← Finset.sum_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hrewrite :
        ∑ v : V, ∑ σ ∈ Ω F L,
            (if σ v = c ∧ (availCard F L σ v : ℝ) < (1 + 1 / Λ v) then
              (1 - pInv F L σ v) *
                (liftFc F Λ L f c σ - EvMinusC F L v c (liftFc F Λ L f c) σ) *
                (liftFc F Λ L f c σ - EvMinusC F L v c (liftFc F Λ L f c) σ)
            else 0) =
          ∑ i : V, ∑ σ ∈ (Ω F L).filter (fun σ => σ i = c ∧ (availCard F L σ i : ℝ) < (1 + 1 / Λ i)),
            (1 - pInv F L σ i) *
              (liftFc F Λ L f c σ - EvMinusC F L i c (liftFc F Λ L f c) σ) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
    rw [hrewrite]
    exact hcomb
  have hDnn : 0 ≤ finInner (Ω F L) f (Lop F L f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg (Ω F L) _
  have hconst120 : 2 * (liftK1 s cm + liftK3 s cp / (θ) ^ 2) ≤ liftCbad s cm cp / (θ) ^ 2 := by
    have hθ2 : 0 < (θ) ^ 2 := sq_pos_of_pos hθpos
    have hθ2_le : (θ) ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ hθ2]
    have h1 : 2 * (liftK1 s cm + liftK3 s cp / (θ) ^ 2) * (θ) ^ 2 =
        2 * liftK1 s cm * (θ) ^ 2 + 2 * liftK3 s cp := by
      field_simp [hθ2.ne']
    have h2 : liftK1 s cm * (θ) ^ 2 ≤ liftK1 s cm := by nlinarith
    unfold liftCbad
    linarith
  calc
    ∑ c ∈ colorUniv L,
        McPred F L (fun σ v => (availCard F L σ v : ℝ) < (1 + 1 / Λ v)) c
          (liftFc F Λ L f c) (liftFc F Λ L f c)
        ≤ ∑ c ∈ colorUniv L, (liftK1 s cm + liftK3 s cp / (θ) ^ 2) * finInner (Ω F L) f (Lc F L c f) :=
          Finset.sum_le_sum fun c _ => hper_c c
    _ = (liftK1 s cm + liftK3 s cp / (θ) ^ 2) * ∑ c ∈ colorUniv L, finInner (Ω F L) f (Lc F L c f) :=
          (Finset.mul_sum _ _ _).symm
    _ = (liftK1 s cm + liftK3 s cp / (θ) ^ 2) * (2 * finInner (Ω F L) f (Lop F L f)) := by
          congr 1
          rw [← finInner_sum_right,
            finInner_congr_right (Ω F L) (fun σ hσ => sum_Lc_eq_two_Lop F L f σ hσ),
            finInner_smul_right]
    _ = (2 * (liftK1 s cm + liftK3 s cp / (θ) ^ 2)) * finInner (Ω F L) f (Lop F L f) := by ring
    _ ≤ (liftCbad s cm cp / (θ) ^ 2) * finInner (Ω F L) f (Lop F L f) :=
          mul_le_mul_of_nonneg_right hconst120 hDnn

end LiftProperties

end ColoringTriangleFree
