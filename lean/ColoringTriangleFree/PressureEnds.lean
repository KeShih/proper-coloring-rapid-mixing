import ColoringTriangleFree.PressureVar

/-!
# Theorem P (pressure bound): the tilted sum `𝒮` as a function of the tilt (Steps 0 and 4)

* elementary bounds on `∑_{c ∈ Γ} ∏_{i ∈ X} u_i^{1{σ_i = c}}` and the resulting bounds on
  `𝒮(u) = E[f² ∑_{c ∈ Γ} ∏_i u_i^{1_i}]`: `(M - k)‖f‖² ≤ 𝒮(u)`, `𝒮(0) ≤ E[a_v f²]`,
  `M‖f‖² - d k‖f‖² ≤ 𝒮(u)` when `1 - u_i ≤ d`, and `𝒮(u) ≤ 𝒮(0) + d k‖f‖²` when `u_i ≤ d`;
* the derivatives of `r ↦ 𝒮(u(r))` and of `r ↦ ⟪Y⟫_r`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Products

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

lemma one_sub_prod_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ g i)
    (h1 : ∀ i ∈ s, g i ≤ 1) : 1 - ∏ i ∈ s, g i ≤ ∑ i ∈ s, (1 - g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h0' : ∀ i ∈ s, 0 ≤ g i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, g i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg h0'
    have hP1 : ∏ i ∈ s, g i ≤ 1 := Finset.prod_le_one h0' h1'
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ih' := ih h0' h1'
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith

lemma tW_of_absent {X : Finset V} (u : V → ℝ) {σ : V → C} {c : C} (h : ∀ i ∈ X, σ i ≠ c) :
    tW X u σ c = 1 := by
  unfold tW
  exact Finset.prod_eq_one fun i hi => if_neg (h i hi)

/-- `1 - ∏ u^{1} ≤ d n_c` when `1 - u_i ≤ d`. -/
lemma one_sub_tW_le {X : Finset V} {u : V → ℝ} {d : ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i)
    (hu1 : ∀ i ∈ X, u i ≤ 1) (hd : ∀ i ∈ X, 1 - u i ≤ d) (σ : V → C) (c : C) :
    1 - tW X u σ c ≤ d * ∑ i ∈ X, tInd i σ c := by
  unfold tW
  have h := one_sub_prod_le X (fun i => if σ i = c then u i else 1)
    (fun i hi => by split_ifs; exacts [hu0 i hi, zero_le_one])
    (fun i hi => by split_ifs; exacts [hu1 i hi, le_rfl])
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  unfold tInd
  split_ifs
  · rw [mul_one]; exact hd i hi
  · simp

/-- `∏ u^{1} ≤ 1{c absent} + d n_c` when `u_i ≤ d`. -/
lemma tW_le_absent_add {X : Finset V} {u : V → ℝ} {d : ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i)
    (hu1 : ∀ i ∈ X, u i ≤ 1) (hd : ∀ i ∈ X, u i ≤ d) (σ : V → C) (c : C) :
    tW X u σ c ≤ (if ∀ i ∈ X, σ i ≠ c then (1 : ℝ) else 0) + d * ∑ i ∈ X, tInd i σ c := by
  have hn0 : 0 ≤ ∑ i ∈ X, tInd i σ c := Finset.sum_nonneg fun i _ => tInd_nonneg i σ c
  by_cases habs : ∀ i ∈ X, σ i ≠ c
  · rw [if_pos habs, tW_of_absent u habs]
    rcases X.eq_empty_or_nonempty with hX | ⟨i, hi⟩
    · subst hX; simp
    · have := mul_nonneg ((hu0 i hi).trans (hd i hi)) hn0
      linarith
  · rw [if_neg habs, zero_add]
    push Not at habs
    obtain ⟨i, hi, hic⟩ := habs
    have hd0 : 0 ≤ d := (hu0 i hi).trans (hd i hi)
    have h1 : tW X u σ c ≤ d := by
      rw [tW_eq_mul_erase u hi, if_pos hic]
      have hW1 : tW (X.erase i) u σ c ≤ 1 :=
        tW_le_one (fun j hj => hu0 j (Finset.mem_of_mem_erase hj))
          (fun j hj => hu1 j (Finset.mem_of_mem_erase hj)) σ c
      have hW0 : 0 ≤ tW (X.erase i) u σ c :=
        tW_nonneg (fun j hj => hu0 j (Finset.mem_of_mem_erase hj)) σ c
      calc u i * tW (X.erase i) u σ c ≤ d * 1 := mul_le_mul (hd i hi) hW1 hW0 hd0
        _ = d := mul_one d
    have h2 : (1 : ℝ) ≤ ∑ i ∈ X, tInd i σ c := by
      have h3 : tInd i σ c ≤ ∑ i ∈ X, tInd i σ c :=
        Finset.single_le_sum (f := fun j => tInd j σ c) (fun j _ => tInd_nonneg j σ c) hi
      have h4 : tInd i σ c = 1 := by unfold tInd; rw [if_pos hic]
      linarith
    calc tW X u σ c ≤ d := h1
      _ = d * 1 := (mul_one d).symm
      _ ≤ d * ∑ i ∈ X, tInd i σ c := mul_le_mul_of_nonneg_left h2 hd0

/-- `∑_{c ∈ Γ} n_c ≤ |X|`. -/
lemma sum_sum_tInd_le (X : Finset V) (Γ : Finset C) (σ : V → C) :
    ∑ c ∈ Γ, ∑ i ∈ X, tInd i σ c ≤ (X.card : ℝ) := by
  rw [Finset.sum_comm]
  calc ∑ i ∈ X, ∑ c ∈ Γ, tInd i σ c ≤ ∑ _i ∈ X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold tInd
        rw [Finset.sum_ite_eq]
        split_ifs <;> norm_num
    _ = (X.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- At least `|Γ| - |X|` colours of `Γ` are absent from `X`. -/
lemma card_absent_ge (X : Finset V) (Γ : Finset C) (σ : V → C) :
    (Γ.card : ℝ) - (X.card : ℝ) ≤
      ((Γ.filter (fun c => ∀ i ∈ X, σ i ≠ c)).card : ℝ) := by
  have hsub : Γ \ X.image σ ⊆ Γ.filter (fun c => ∀ i ∈ X, σ i ≠ c) := by
    intro c hc
    rw [Finset.mem_sdiff] at hc
    rw [Finset.mem_filter]
    exact ⟨hc.1, fun i hi hic => hc.2 (Finset.mem_image.mpr ⟨i, hi, hic⟩)⟩
  have h1 : Γ.card - (X.image σ).card ≤ (Γ \ X.image σ).card := Finset.le_card_sdiff _ _
  have h2 : (X.image σ).card ≤ X.card := Finset.card_image_le
  have h3 : (Γ \ X.image σ).card ≤ (Γ.filter (fun c => ∀ i ∈ X, σ i ≠ c)).card :=
    Finset.card_le_card hsub
  have h4 : Γ.card ≤ (Γ.filter (fun c => ∀ i ∈ X, σ i ≠ c)).card + X.card := by omega
  have h5 : (Γ.card : ℝ) ≤ ((Γ.filter (fun c => ∀ i ∈ X, σ i ≠ c)).card : ℝ) + (X.card : ℝ) := by
    exact_mod_cast h4
  linarith

end Products

section SBounds

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
  (X : Finset V) (Γ : (V → C) → Finset C) (f : (V → C) → ℝ)

lemma pairE_one_eq (u : V → ℝ) :
    pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) =
      finE (Ω F L) (fun σ => f σ ^ 2 * ∑ c ∈ Γ σ, tW X u σ c) := by
  unfold pairE
  refine finE_congr _ fun σ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by unfold tM; ring

/-- `(M - k) ‖f‖² ≤ 𝒮(u)`. -/
lemma S_ge {u : V → ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i) {Mn : ℕ}
    (hΓ : ∀ σ ∈ Ω F L, (Γ σ).card = Mn) :
    ((Mn : ℝ) - (X.card : ℝ)) * finNormSq (Ω F L) f ≤
      pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  rw [pairE_one_eq, finNormSq_eq_finE_sq, ← finE_smul]
  refine finE_mono _ fun σ hσ => ?_
  have h1 : ((Mn : ℝ) - (X.card : ℝ)) ≤ ∑ c ∈ Γ σ, tW X u σ c := by
    have h2 := card_absent_ge X (Γ σ) σ
    rw [hΓ σ hσ] at h2
    have h3 : (((Γ σ).filter (fun c => ∀ i ∈ X, σ i ≠ c)).card : ℝ) =
        ∑ c ∈ Γ σ, (if ∀ i ∈ X, σ i ≠ c then (1 : ℝ) else 0) :=
      (Finset.sum_boole _ _).symm
    have h4 : ∑ c ∈ Γ σ, (if ∀ i ∈ X, σ i ≠ c then (1 : ℝ) else 0) ≤
        ∑ c ∈ Γ σ, tW X u σ c := by
      refine Finset.sum_le_sum fun c _ => ?_
      split_ifs with habs
      · rw [tW_of_absent u habs]
      · exact tW_nonneg hu0 σ c
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (f σ))
  linarith

/-- `𝒮(0) ≤ E[a_v f²]`. -/
lemma S_zero_le {u : V → ℝ} (hu : ∀ i ∈ X, u i = 0) (v : V)
    (hfree : ∀ σ ∈ Ω F L, ∀ c ∈ Γ σ, (∀ i ∈ X, σ i ≠ c) → c ∈ avail F L σ v) :
    pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) ≤
      finE (Ω F L) (fun σ => (availCard F L σ v : ℝ) * f σ ^ 2) := by
  rw [pairE_one_eq]
  refine finE_mono _ fun σ hσ => ?_
  have h1 : ∑ c ∈ Γ σ, tW X u σ c ≤ (availCard F L σ v : ℝ) := by
    have h2 : ∀ c ∈ Γ σ, tW X u σ c = if ∀ i ∈ X, σ i ≠ c then (1 : ℝ) else 0 := by
      intro c _
      split_ifs with habs
      · exact tW_of_absent u habs
      · push Not at habs
        obtain ⟨i, hi, hic⟩ := habs
        unfold tW
        exact Finset.prod_eq_zero hi (by rw [if_pos hic, hu i hi])
    rw [Finset.sum_congr rfl h2, Finset.sum_boole]
    have h3 : (Γ σ).filter (fun c => ∀ i ∈ X, σ i ≠ c) ⊆ avail F L σ v := by
      intro c hc
      rw [Finset.mem_filter] at hc
      exact hfree σ hσ c hc.1 hc.2
    unfold availCard
    exact_mod_cast Finset.card_le_card h3
  have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (f σ))
  linarith

/-- `M ‖f‖² - d k ‖f‖² ≤ 𝒮(u)` when `1 - u_i ≤ d`. -/
lemma S_ge_top {u : V → ℝ} {d : ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i) (hu1 : ∀ i ∈ X, u i ≤ 1)
    (hd0 : 0 ≤ d) (hd : ∀ i ∈ X, 1 - u i ≤ d) {Mn : ℕ}
    (hΓ : ∀ σ ∈ Ω F L, (Γ σ).card = Mn) :
    ((Mn : ℝ) - d * (X.card : ℝ)) * finNormSq (Ω F L) f ≤
      pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  rw [pairE_one_eq, finNormSq_eq_finE_sq, ← finE_smul]
  refine finE_mono _ fun σ hσ => ?_
  have h1 : (Mn : ℝ) - d * (X.card : ℝ) ≤ ∑ c ∈ Γ σ, tW X u σ c := by
    have h2 : ∑ c ∈ Γ σ, (1 - tW X u σ c) ≤ d * (X.card : ℝ) := by
      calc ∑ c ∈ Γ σ, (1 - tW X u σ c) ≤ ∑ c ∈ Γ σ, d * ∑ i ∈ X, tInd i σ c :=
            Finset.sum_le_sum fun c _ => one_sub_tW_le hu0 hu1 hd σ c
        _ = d * ∑ c ∈ Γ σ, ∑ i ∈ X, tInd i σ c := by rw [Finset.mul_sum]
        _ ≤ d * (X.card : ℝ) := mul_le_mul_of_nonneg_left (sum_sum_tInd_le X (Γ σ) σ) hd0
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hΓ σ hσ] at h2
    linarith
  have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (f σ))
  linarith

/-- `𝒮(u) ≤ 𝒮(0) + d k ‖f‖²` when `u_i ≤ d`. -/
lemma S_le_bot {u u₀ : V → ℝ} {d : ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i) (hu1 : ∀ i ∈ X, u i ≤ 1)
    (hd0 : 0 ≤ d) (hd : ∀ i ∈ X, u i ≤ d) (hu₀ : ∀ i ∈ X, u₀ i = 0) :
    pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) ≤
      pairE (Ω F L) Γ (tM X f u₀) (fun _ _ => 1) +
        d * (X.card : ℝ) * finNormSq (Ω F L) f := by
  rw [pairE_one_eq, pairE_one_eq, finNormSq_eq_finE_sq, ← finE_smul, ← finE_add]
  refine finE_mono _ fun σ hσ => ?_
  have h1 : ∑ c ∈ Γ σ, tW X u σ c ≤ ∑ c ∈ Γ σ, tW X u₀ σ c + d * (X.card : ℝ) := by
    have h2 : ∀ c ∈ Γ σ, tW X u₀ σ c = if ∀ i ∈ X, σ i ≠ c then (1 : ℝ) else 0 := by
      intro c _
      split_ifs with habs
      · exact tW_of_absent u₀ habs
      · push Not at habs
        obtain ⟨i, hi, hic⟩ := habs
        unfold tW
        exact Finset.prod_eq_zero hi (by rw [if_pos hic, hu₀ i hi])
    calc ∑ c ∈ Γ σ, tW X u σ c
        ≤ ∑ c ∈ Γ σ, ((if ∀ i ∈ X, σ i ≠ c then (1 : ℝ) else 0) + d * ∑ i ∈ X, tInd i σ c) :=
          Finset.sum_le_sum fun c _ => tW_le_absent_add hu0 hu1 hd σ c
      _ = ∑ c ∈ Γ σ, tW X u₀ σ c + d * ∑ c ∈ Γ σ, ∑ i ∈ X, tInd i σ c := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_congr rfl h2]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (sum_sum_tInd_le X (Γ σ) σ) hd0
          linarith
  have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (f σ))
  linarith

end SBounds

section Derivatives

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

private lemma hasDerivAt_finset_prod_fun' {S : Finset V} {g : V → ℝ → ℝ} {g' : V → ℝ} {t : ℝ}
    (hg : ∀ i ∈ S, HasDerivAt (g i) (g' i) t) :
    HasDerivAt (fun s => ∏ i ∈ S, g i s)
      (∑ i ∈ S, g' i * ∏ j ∈ S.erase i, g j t) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a S ha ih =>
    have hfun : (fun s => ∏ i ∈ insert a S, g i s) = fun s => g a s * ∏ i ∈ S, g i s := by
      ext s; exact Finset.prod_insert ha
    rw [hfun]
    have hmul := (hg a (Finset.mem_insert_self a S)).fun_mul
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have herase : (insert a S).erase i = insert a (S.erase i) :=
      Finset.erase_insert_of_ne hia.symm
    have hnot : a ∉ S.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hnot]
    ring

/-- The derivative of the tilt weight along `r ↦ u(r)`. -/
lemma hasDerivAt_tW {X : Finset V} {y : V → ℝ} (hy : ∀ i ∈ X, 0 ≤ y i) {r : ℝ} (hr : 0 < r)
    (σ : V → C) (c : C) :
    HasDerivAt (fun t => tW X (fun i => pU (y i) t) σ c)
      (tW X (fun i => pU (y i) r) σ c * tY X (fun i => pW (y i) r) σ c) r := by
  let g : V → ℝ → ℝ := fun i t => if σ i = c then pU (y i) t else 1
  let g' : V → ℝ := fun i => if σ i = c then pU' (y i) r else 0
  have hg : ∀ i ∈ X, HasDerivAt (g i) (g' i) r := by
    intro i _
    simp only [g, g']
    split_ifs
    · exact hasDerivAt_pU (y i) r
    · exact hasDerivAt_const r (1 : ℝ)
  have hprod := hasDerivAt_finset_prod_fun' (S := X) (g := g) (g' := g') (t := r) hg
  refine hprod.congr_deriv ?_
  unfold tY
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [tW_eq_mul_erase _ hi]
  show g' i * ∏ j ∈ X.erase i, g j r = _
  simp only [g, g', tInd, tW, pW]
  split_ifs with hic
  · have hpos := (pU_pos (hy i hi) hr).ne'
    field_simp
  · ring

lemma hasDerivAt_tY {X : Finset V} {y : V → ℝ} (hy : ∀ i ∈ X, 0 ≤ y i) {r : ℝ} (hr : 0 < r)
    (σ : V → C) (c : C) :
    HasDerivAt (fun t => tY X (fun i => pW (y i) t) σ c)
      (∑ i ∈ X, (-(pW (y i) r * pZ (y i) r)) * tInd i σ c) r := by
  unfold tY
  exact HasDerivAt.fun_sum fun i hi => (hasDerivAt_pW (hy i hi) hr).mul_const (tInd i σ c)

lemma hasDerivAt_finE_sum {α C : Type*} (S : Finset α) (Γ : α → Finset C)
    (A : ℝ → α → C → ℝ) (A' : α → C → ℝ) (r : ℝ)
    (hA : ∀ σ ∈ S, ∀ c ∈ Γ σ, HasDerivAt (fun t => A t σ c) (A' σ c) r) :
    HasDerivAt (fun t => finE S (fun σ => ∑ c ∈ Γ σ, A t σ c))
      (finE S (fun σ => ∑ c ∈ Γ σ, A' σ c)) r := by
  unfold finE
  refine HasDerivAt.div_const ?_ _
  exact HasDerivAt.fun_sum fun σ hσ => HasDerivAt.fun_sum fun c hc => hA σ hσ c hc

variable (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
  (X : Finset V) (Γ : (V → C) → Finset C) (f : (V → C) → ℝ)

/-- `𝒮'(r) = ⟪Y⟫_r`. -/
lemma hasDerivAt_S {y : V → ℝ} (hy : ∀ i ∈ X, 0 ≤ y i) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => pairE (Ω F L) Γ (tM X f (fun i => pU (y i) t)) (fun _ _ => 1))
      (pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r)) (tY X (fun i => pW (y i) r))) r := by
  unfold pairE
  refine hasDerivAt_finE_sum (Ω F L) Γ
    (fun t σ c => tM X f (fun i => pU (y i) t) σ c * 1)
    (fun σ c => tM X f (fun i => pU (y i) r) σ c * tY X (fun i => pW (y i) r) σ c) r ?_
  intro σ _ c _
  have h1 := ((hasDerivAt_tW hy hr σ c).const_mul (f σ ^ 2)).mul_const 1
  refine h1.congr_deriv ?_
  unfold tM
  ring

/-- `(⟪Y⟫_r)' = ⟪Y² + Y'⟫_r` with `Y' = -∑_i w_i z_i 1_i`. -/
lemma hasDerivAt_S1 {y : V → ℝ} (hy : ∀ i ∈ X, 0 ≤ y i) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun t => pairE (Ω F L) Γ (tM X f (fun i => pU (y i) t)) (tY X (fun i => pW (y i) t)))
      (pairE (Ω F L) Γ (tM X f (fun i => pU (y i) r))
        (fun σ c => tY X (fun i => pW (y i) r) σ c ^ 2 +
          ∑ i ∈ X, (-(pW (y i) r * pZ (y i) r)) * tInd i σ c)) r := by
  unfold pairE
  refine hasDerivAt_finE_sum (Ω F L) Γ
    (fun t σ c => tM X f (fun i => pU (y i) t) σ c * tY X (fun i => pW (y i) t) σ c)
    (fun σ c => tM X f (fun i => pU (y i) r) σ c *
      (tY X (fun i => pW (y i) r) σ c ^ 2 +
        ∑ i ∈ X, (-(pW (y i) r * pZ (y i) r)) * tInd i σ c)) r ?_
  intro σ _ c _
  have h1 := ((hasDerivAt_tW hy hr σ c).const_mul (f σ ^ 2)).mul (hasDerivAt_tY hy hr σ c)
  refine h1.congr_deriv ?_
  unfold tM
  ring

end Derivatives

end ColoringTriangleFree
