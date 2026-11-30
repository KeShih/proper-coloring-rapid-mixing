import ColoringFiveQuarters.MainTheorem
import ColoringTriangleFree.LiftStep4

/-!
# Lemma C2 (capped lift, general caps) and Theorem C (comparison theorem)

* `capped_lift`: Lemma C2 of the spine, the generalisation of Lemma 4.2 of the 5/4 paper to list
  surplus `sΔ`, caps in `[c₋/Δ, c₊/Δ]` and hard-core gap hypothesis (HC).
* `comparison_bochner`, `comparison_theorem`: Theorem C of the spine.  Under (HC) and the
  availability hypothesis (AV), `‖L_F f‖² ≥ (θ/20) ⟨f, L_F f⟩` and
  `⟨f, L_F f⟩ ≥ (θ/20) Var_μ(f)` for all `Δ ≥ ΔstarC s c₋ c₊ θ K`.

The assembly follows Section 5, Steps 1-2 of the 5/4 paper
(`ColoringFiveQuarters.padded_bochner_inequality`), with the rare-event domination replaced by
the hypothesis (AV).
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Helpers

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-! ### Algebraic helper lemmas (copies of private lemmas of the 5/4 development) -/

/-- Predicate-restricted analogue of `sum_Mc_eq`:
`∑ c ∈ colorUniv L, McPred F L pred c f f = ∑ v, E[1_{pred σ v} (Q_v f σ)² / (1 - p_v)]`. -/
lemma sum_McPred_eq (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (pred : (V → C) → V → Prop) [∀ σ v, Decidable (pred σ v)] (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, McPred F L pred c f f =
      ∑ v : V, finE (Ω F L) (fun σ =>
        if pred σ v then (Qv F L v f σ) ^ 2 / (1 - pInv F L σ v) else 0) := by
  unfold McPred
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← finE_sum]
  refine finE_congr (Ω F L) fun σ hσ => ?_
  have hmem : σ v ∈ colorUniv L := by
    unfold colorUniv
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hσ).1 v⟩
  by_cases hp : pred σ v
  · simp only [hp, and_true, ↓reduceIte]
    rw [Finset.sum_ite_eq (colorUniv L) (σ v), if_pos hmem]
    have hQv : Qv F L v f σ = (1 - pInv F L σ v) * (f σ - EvMinusC F L v (σ v) f σ) := by
      have hmem_av : σ v ∈ avail F L σ v := by
        simp only [avail, Finset.mem_filter]
        exact ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hσ).1 v,
          fun u hu => (Finset.mem_filter.mp hσ).2 u v hu.symm⟩
      have hcard_pos : 0 < availCard F L σ v := Finset.card_pos.mpr ⟨σ v, hmem_av⟩
      by_cases ha1 : availCard F L σ v = 1
      · have hp1 : pInv F L σ v = 1 := by simp [pInv, ha1]
        have hsing : avail F L σ v = {σ v} := by
          have := Finset.card_eq_one.mp ha1
          rcases this with ⟨a, ha⟩
          rw [ha] at hmem_av ⊢
          rw [Finset.mem_singleton.mp hmem_av]
        have hQv0 : Qv F L v f σ = 0 := by
          unfold Qv Pv
          rw [ha1, hsing]
          simp [recolor_self]
        simp [hp1, hQv0]
      · have ha2 : 2 ≤ availCard F L σ v := by omega
        have ha_ne : (availCard F L σ v : ℝ) ≠ 0 := by positivity
        have ha_sub_ne : (availCard F L σ v : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (availCard F L σ v : ℝ) := by exact_mod_cast ha2
          linarith
        unfold Qv Pv pInv EvMinusC
        rw [if_pos rfl, ← Finset.add_sum_erase _ _ hmem_av, recolor_self]
        field_simp [ha_ne, ha_sub_ne]
        ring
    rw [hQv]
    by_cases h1 : 1 - pInv F L σ v = 0
    · simp [h1]
    · field_simp [h1]
  · simp [hp]

/-- Linearity of `EvMinusC` under subtraction. -/
lemma EvMinusC_sub (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (c : C) (f g : (V → C) → ℝ) (σ : V → C) :
    EvMinusC F L v c (fun τ => f τ - g τ) σ =
      EvMinusC F L v c f σ - EvMinusC F L v c g σ := by
  unfold EvMinusC
  by_cases h : σ v = c
  · simp only [h, ↓reduceIte, Finset.sum_sub_distrib, sub_div]
  · simp [h]

/-- Linearity of `Vc` in the first argument under subtraction. -/
lemma Vc_sub_left (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (f g h : (V → C) → ℝ) :
    Vc F L c (fun τ => f τ - g τ) h = Vc F L c f h - Vc F L c g h := by
  unfold Vc
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← finE_sub]
  refine finE_congr (Ω F L) fun σ _ => ?_
  by_cases hvc : σ v = c
  · simp only [hvc, ↓reduceIte, CovMinusC, EvMinusC_sub]
    have hsum :
        ∑ b ∈ (avail F L σ v).erase c,
          (f (recolor σ v b) - g (recolor σ v b) -
            (EvMinusC F L v c f σ - EvMinusC F L v c g σ)) *
          (h (recolor σ v b) - EvMinusC F L v c h σ) =
        (∑ b ∈ (avail F L σ v).erase c,
          (f (recolor σ v b) - EvMinusC F L v c f σ) *
          (h (recolor σ v b) - EvMinusC F L v c h σ)) -
        (∑ b ∈ (avail F L σ v).erase c,
          (g (recolor σ v b) - EvMinusC F L v c g σ) *
          (h (recolor σ v b) - EvMinusC F L v c h σ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, sub_div, mul_sub]
  · simp [hvc]

/-- `McPred` vanishes on `(g, f)` whenever `McPred pred c g g = 0` and `∀ v, deg v + 2 ≤ |L v|`. -/
lemma McPred_eq_zero_of_diag_zero (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (hL2 : ∀ v, F.degree v + 2 ≤ (L v).card)
    (pred : (V → C) → V → Prop) [∀ σ v, Decidable (pred σ v)]
    (c : C) (g f : (V → C) → ℝ)
    (h0 : McPred F L pred c g g = 0) :
    McPred F L pred c g f = 0 := by
  have h1sub_pos : ∀ σ ∈ Ω F L, ∀ v : V, 0 < 1 - pInv F L σ v := by
    intro σ _ v
    have h2 : 2 ≤ availCard F L σ v := by
      have := availCard_ge_sub_degree F L σ v
      have := hL2 v
      omega
    have h2r : (2 : ℝ) ≤ (availCard F L σ v : ℝ) := by exact_mod_cast h2
    unfold pInv
    have hlt : 1 / (availCard F L σ v : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hterm_nn : ∀ v : V, 0 ≤ finE (Ω F L) (fun σ =>
      if σ v = c ∧ pred σ v then
        (1 - pInv F L σ v) * (g σ - EvMinusC F L v c g σ) * (g σ - EvMinusC F L v c g σ)
      else 0) := by
    intro v
    refine finE_nonneg (Ω F L) fun σ hσ => ?_
    split_ifs
    · have hpos := h1sub_pos σ hσ v
      rw [mul_assoc]
      exact mul_nonneg hpos.le (mul_self_nonneg _)
    · exact le_rfl
  unfold McPred at h0 ⊢
  refine Finset.sum_eq_zero fun v _ => ?_
  have hv0 : finE (Ω F L) (fun σ =>
      if σ v = c ∧ pred σ v then
        (1 - pInv F L σ v) * (g σ - EvMinusC F L v c g σ) * (g σ - EvMinusC F L v c g σ)
      else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hterm_nn w)).mp h0 v (Finset.mem_univ v)
  by_cases hΩ : (Ω F L).card = 0
  · simp [finE, hΩ]
  have hΩpos : (0 : ℝ) < ((Ω F L).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΩ
  have hsum0 : ∑ σ ∈ Ω F L,
      (if σ v = c ∧ pred σ v then
        (1 - pInv F L σ v) * (g σ - EvMinusC F L v c g σ) * (g σ - EvMinusC F L v c g σ)
      else 0) = 0 := by
    unfold finE at hv0
    exact (div_eq_zero_iff.mp hv0).resolve_right hΩpos.ne'
  have hpoint0 : ∀ σ ∈ Ω F L,
      (if σ v = c ∧ pred σ v then
        (1 - pInv F L σ v) * (g σ - EvMinusC F L v c g σ) * (g σ - EvMinusC F L v c g σ)
      else 0) = 0 := by
    intro σ hσ
    exact (Finset.sum_eq_zero_iff_of_nonneg fun τ hτ => by
      split_ifs
      · rw [mul_assoc]; exact mul_nonneg (h1sub_pos τ hτ v).le (mul_self_nonneg _)
      · exact le_rfl).mp hsum0 σ hσ
  have hcongr : finE (Ω F L) (fun σ =>
      if σ v = c ∧ pred σ v then
        (1 - pInv F L σ v) * (g σ - EvMinusC F L v c g σ) * (f σ - EvMinusC F L v c f σ)
      else 0) = finE (Ω F L) (fun _ => 0) := by
    refine finE_congr (Ω F L) fun σ hσ => ?_
    have hp := hpoint0 σ hσ
    by_cases hcond : σ v = c ∧ pred σ v
    · rw [if_pos hcond] at hp ⊢
      have hpos := h1sub_pos σ hσ v
      rw [mul_assoc] at hp
      have hsq : (g σ - EvMinusC F L v c g σ) * (g σ - EvMinusC F L v c g σ) = 0 :=
        (mul_eq_zero.mp hp).resolve_left hpos.ne'
      have hdiff : g σ - EvMinusC F L v c g σ = 0 := mul_self_eq_zero.mp hsq
      simp [hdiff]
    · rw [if_neg hcond]
  rw [hcongr]
  simp [finE]

/-- Pointwise AM–GM for `Vc`:
`- Vc F L c g f ≤ Vc F L c g g + (1 / 4) * Vc F L c f f`. -/
lemma neg_Vc_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (hL2 : ∀ v, F.degree v + 2 ≤ (L v).card) (c : C) (g f : (V → C) → ℝ) :
    -Vc F L c g f ≤ Vc F L c g g + (1 / 4 : ℝ) * Vc F L c f f := by
  unfold Vc
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hneg :
      -finE (Ω F L) (fun σ => if σ v = c then (1 - pInv F L σ v) * CovMinusC F L v c g f σ else 0) =
      finE (Ω F L) (fun σ => -(if σ v = c then (1 - pInv F L σ v) * CovMinusC F L v c g f σ else 0)) := by
    rw [← neg_one_mul, ← finE_smul]
    refine finE_congr (Ω F L) fun σ _ => by ring
  rw [hneg, ← finE_smul, ← finE_add]
  refine finE_mono (Ω F L) fun σ hσ => ?_
  by_cases hvc : σ v = c
  · simp only [hvc, ↓reduceIte, CovMinusC]
    have h2 : 2 ≤ availCard F L σ v := by
      have := availCard_ge_sub_degree F L σ v
      have := hL2 v
      omega
    have h2r : (2 : ℝ) ≤ (availCard F L σ v : ℝ) := by exact_mod_cast h2
    have ha_sub_pos : (0 : ℝ) < (availCard F L σ v : ℝ) - 1 := by linarith
    have h1sub_nn : 0 ≤ 1 - pInv F L σ v := by
      unfold pInv
      have hle : 1 / (availCard F L σ v : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hpt :
        -(∑ b ∈ (avail F L σ v).erase c,
          (g (recolor σ v b) - EvMinusC F L v c g σ) *
          (f (recolor σ v b) - EvMinusC F L v c f σ)) ≤
        (∑ b ∈ (avail F L σ v).erase c,
          (g (recolor σ v b) - EvMinusC F L v c g σ) *
          (g (recolor σ v b) - EvMinusC F L v c g σ)) +
        (1 / 4 : ℝ) * (∑ b ∈ (avail F L σ v).erase c,
          (f (recolor σ v b) - EvMinusC F L v c f σ) *
          (f (recolor σ v b) - EvMinusC F L v c f σ)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      set x := g (recolor σ v b) - EvMinusC F L v c g σ
      set y := f (recolor σ v b) - EvMinusC F L v c f σ
      nlinarith [sq_nonneg (x + y / 2)]
    have hdiv := div_le_div_of_nonneg_right hpt ha_sub_pos.le
    rw [neg_div, add_div, mul_div_assoc] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv h1sub_nn
    linarith
  · simp [hvc]

/-- Pointwise AM–GM for `McPred` with weight `α > 0`:
`McPred pred c g f ≤ (1 / (4 * α)) * McPred pred c g g + α * McPred pred c f f`. -/
lemma McPred_le_amgm (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (hL2 : ∀ v, F.degree v + 2 ≤ (L v).card)
    (pred : (V → C) → V → Prop) [∀ σ v, Decidable (pred σ v)]
    (c : C) (g f : (V → C) → ℝ) {α : ℝ} (hα : 0 < α) :
    McPred F L pred c g f ≤
      (1 / (4 * α)) * McPred F L pred c g g + α * McPred F L pred c f f := by
  unfold McPred
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← finE_smul, ← finE_smul, ← finE_add]
  refine finE_mono (Ω F L) fun σ hσ => ?_
  by_cases hcond : σ v = c ∧ pred σ v
  · rw [if_pos hcond, if_pos hcond, if_pos hcond]
    have h2 : 2 ≤ availCard F L σ v := by
      have := availCard_ge_sub_degree F L σ v
      have := hL2 v
      omega
    have h2r : (2 : ℝ) ≤ (availCard F L σ v : ℝ) := by exact_mod_cast h2
    have h1sub_nn : 0 ≤ 1 - pInv F L σ v := by
      unfold pInv
      have hle : 1 / (availCard F L σ v : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    set x := g σ - EvMinusC F L v c g σ
    set y := f σ - EvMinusC F L v c f σ
    have hxy : x * y ≤ (1 / (4 * α)) * (x * x) + α * (y * y) := by
      have hsq : 0 ≤ (x - 2 * α * y) ^ 2 := sq_nonneg _
      have h4 : 0 < 4 * α := by linarith
      rw [div_mul_eq_mul_div, one_mul]
      have hkey : 4 * α * (x * y) ≤ x * x + 4 * α * (α * (y * y)) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hkey h4.le
      have hlhs : 4 * α * (x * y) / (4 * α) = x * y := by field_simp [hα.ne']
      have hrhs : (x * x + 4 * α * (α * (y * y))) / (4 * α) =
          x * x / (4 * α) + α * (y * y) := by field_simp [hα.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hxy h1sub_nn
    linarith
  · rw [if_neg hcond, if_neg hcond, if_neg hcond]; ring_nf; exact le_rfl

/-- Pointwise AM–GM for `finInner` with weight `α > 0`:
`finInner Ω₀ g h ≤ (1 / (4 * α)) * finNormSq Ω₀ g + α * finNormSq Ω₀ h`. -/
lemma finInner_le_amgm {α_ty : Type*} (Ω₀ : Finset α_ty) (g h : α_ty → ℝ)
    {α : ℝ} (hα : 0 < α) :
    finInner Ω₀ g h ≤ (1 / (4 * α)) * finNormSq Ω₀ g + α * finNormSq Ω₀ h := by
  unfold finNormSq finInner
  rw [← finE_smul, ← finE_smul, ← finE_add]
  refine finE_mono Ω₀ fun σ _ => ?_
  have hsq : 0 ≤ (g σ - 2 * α * h σ) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * α := by linarith
  have hkey : 4 * α * (g σ * h σ) ≤ g σ * g σ + 4 * α * (α * (h σ * h σ)) := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hkey h4.le
  have hlhs : 4 * α * (g σ * h σ) / (4 * α) = g σ * h σ := by field_simp [hα.ne']
  have hrhs : (g σ * g σ + 4 * α * (α * (h σ * h σ))) / (4 * α) =
      (1 / (4 * α)) * (g σ * g σ) + α * (h σ * h σ) := by field_simp [hα.ne']
  linarith

end Helpers

section CappedLift

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- **Lemma C2 (capped lift, general caps).**
Let `F` have maximum degree at most `Δ`, lists of surplus `sΔ` with `sΔ ≥ 4` (this is the
condition `Δ ≥ Δ(s)`), caps `c₋/Δ ≤ Λ_v ≤ c₊/Δ` with `0 < c₋ ≤ c₊`, and assume (HC) with
`θ ∈ (0, 1]`.  For every `f` the functions `f_c = liftFc F Λ L f c` satisfy

1. `∑_c ‖f - f_c‖² ≤ (2/θ) D`;
2. `M_c^good(f_c) = 0` for every colour `c`;
3. `∑_c M_c^bad(f_c) ≤ (C_bad/θ²) D`;
4. `∑_c V_c(f - f_c) ≤ (K_d D + K_o Θ(f))/(θ Δ) + (C₂/(θ² Δ²)) D`,

where `D = ⟨f, L_F f⟩`, "bad" means `a_v < 1 + 1/Λ_v`, and
`C_bad = liftCbad s c₋ c₊`, `K_d = 1/s`, `K_o = (1 + 1/s)/s`, `C₂ = liftC2 s c₊` depend only on
`(s, c₋, c₊)`. -/
theorem capped_lift
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (L : V → Finset C) (Λ : V → ℝ)
    (s cm cp θ : ℝ)
    (hs : 0 < s) (hsΔ : 4 ≤ s * (Δ : ℝ))
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (hcm : 0 < cm) (hcmcp : cm ≤ cp)
    (hΛ : ∀ v, cm / (Δ : ℝ) ≤ Λ v ∧ Λ v ≤ cp / (Δ : ℝ))
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hHC : HCGap F Λ θ)
    (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < 1 + 1 / Λ v)] :
    ∃ fc : C → (V → C) → ℝ,
      (∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ) ≤
        (2 / θ) * finInner (Ω F L) f (Lop F L f)) ∧
      (∀ c ∈ colorUniv L,
        McPred F L (fun σ v => ¬ ((availCard F L σ v : ℝ) < 1 + 1 / Λ v)) c (fc c) (fc c) = 0) ∧
      (∑ c ∈ colorUniv L,
        McPred F L (fun σ v => (availCard F L σ v : ℝ) < 1 + 1 / Λ v) c (fc c) (fc c) ≤
        (liftCbad s cm cp / θ ^ 2) * finInner (Ω F L) f (Lop F L f)) ∧
      (∑ c ∈ colorUniv L,
        Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ) ≤
        (liftKd s * finInner (Ω F L) f (Lop F L f) + liftKo s * Theta F L f) / (θ * (Δ : ℝ)) +
        (liftC2 s cp / (θ ^ 2 * (Δ : ℝ) ^ 2)) * finInner (Ω F L) f (Lop F L f)) := by
  have hH : LiftHyp F Δ L Λ s cm cp θ :=
    { hdeg := hdeg, hs := hs, hsΔ := hsΔ, hL := hL, hcm := hcm, hcmcp := hcmcp,
      hΛlo := fun v => (hΛ v).1, hΛhi := fun v => (hΛ v).2, hθ := hθ, hθ1 := hθ1, hHC := hHC }
  exact ⟨liftFc F Λ L f,
    step1_displacement hH f,
    fun c _ => step1_good_vanish hH f c,
    step3_bad_mean_energy hH f,
    step4_variance_sensitivity hH f⟩

end CappedLift

section ComparisonTheorem

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Hypothesis (AV) of Theorem C: for every vertex `v` and every `g`,
`E_μ[1{a_v < 1 + 1/Λ_v} g²] ≤ (K/Δ) (E(g) + ‖g‖²/Δ)`,
where `E(g) = ⟨g, L_F g⟩` is the unit-rate Dirichlet form. -/
def AVHyp (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Λ : V → ℝ)
    (Δ : ℕ) (K : ℝ) : Prop :=
  ∀ (v : V) (g : (V → C) → ℝ),
    finE (Ω F L) (fun σ =>
      if (availCard F L σ v : ℝ) < 1 + 1 / Λ v then (g σ) ^ 2 else 0) ≤
    (K / (Δ : ℝ)) * (finInner (Ω F L) g (Lop F L g) + finNormSq (Ω F L) g / (Δ : ℝ))

/-- Constant of the global bad-vertex energy bound: `C_glob(s, K) = K (28 + 74/s)`. -/
noncomputable def CglobC (s K : ℝ) : ℝ := K * (28 + 74 / s)

/-- Auxiliary constant collecting all `O(1/Δ)` error coefficients of the Bochner closure. -/
noncomputable def AconstC (s cm cp K : ℝ) : ℝ :=
  4 / s + 12 / s ^ 2 + liftKd s + (16 + 38 / s) * liftKo s +
    liftCbad s cm cp * CglobC s K + liftC2 s cp + 4

/-- The threshold `Δ_*(s, c₋, c₊, θ, K)` of Theorem C (an explicit function of the parameters). -/
noncomputable def ΔstarC (s cm cp θ K : ℝ) : ℝ :=
  4 / s + 16 * AconstC s cm cp K / θ ^ 2

/-- `∑_{u,v} ‖Q_u Q_v f‖² ≤ (1 + 8/s) D + (3/4) Θ(f)`: the diagonal gives `D`, non-adjacent
pairs give `Θ_{uv}/4`, and adjacent pairs are bounded by Lemma C1(4). -/
lemma sum_all_QuQv_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (Δ : ℕ) (s₀ : ℝ) (hdeg : ∀ v, F.degree v ≤ Δ) (hs0 : 3 ≤ s₀)
    (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card) (f : (V → C) → ℝ) :
    ∑ v : V, ∑ u : V, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
      (1 + 8 * (Δ : ℝ) / s₀) * finInner (Ω F L) f (Lop F L f) + (3 / 4) * Theta F L f := by
  rw [Finset.sum_comm]
  have hpt : ∀ u : V,
      ∑ v : V, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
        finNormSq (Ω F L) (Qv F L u f) +
          ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) +
          (1 / 4) * ∑ v ∈ Finset.univ.erase u, ThetaUV F L u v f := by
    intro u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hdiag : finNormSq (Ω F L) (Qv F L u (Qv F L u f)) = finNormSq (Ω F L) (Qv F L u f) :=
      finNormSq_congr (Ω F L) fun σ hσ => Qv_idem hσ u f
    rw [hdiag, add_assoc]
    refine add_le_add le_rfl ?_
    have hterm : ∀ v ∈ Finset.univ.erase u,
        finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
          (if F.Adj u v then finNormSq (Ω F L) (Qv F L u (Qv F L v f)) else 0) +
            (1 / 4) * ThetaUV F L u v f := by
      intro v hv
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      by_cases hadj : F.Adj u v
      · rw [if_pos hadj]
        linarith [ThetaUV_nonneg F L u v f]
      · rw [if_neg hadj, zero_add]
        have hΘ : ThetaUV F L u v f = 4 * finNormSq (Ω F L) (Qv F L u (Qv F L v f)) := by
          rw [ThetaUV_eq_four_Huv_nonadj L (Ne.symm hvu) hadj f,
            Huv_eq_normSq_QvQv_nonadj L (Ne.symm hvu) hadj f]
        rw [hΘ]; linarith
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨(F.ne_of_adj h).symm, h⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hpt u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← finInner_Lop_eq_sum_normSq] at hsum
  have hadj := sum_adj_QuQv_le F L Δ s₀ hdeg hs0 hL f
  have hΘdef : ∑ u : V, ∑ v ∈ Finset.univ.erase u, ThetaUV F L u v f = Theta F L f := rfl
  rw [hΘdef] at hsum
  linarith

/-- **Global bad-vertex energy from (AV)** (replaces Step 1 of Section 5 of the 5/4 paper):
`∑_c M_c^bad(f) ≤ (C_glob/Δ) (‖L f‖² + ⟨f, L f⟩)`. -/
theorem global_bad_energy_of_AV
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (L : V → Finset C) (Λ : V → ℝ)
    (s K : ℝ) (hs : 0 < s) (hsΔ : 4 ≤ s * (Δ : ℝ))
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (hK : 0 ≤ K) (hAV : AVHyp F L Λ Δ K)
    (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < 1 + 1 / Λ v)] :
    ∑ c ∈ colorUniv L,
      McPred F L (fun σ v => (availCard F L σ v : ℝ) < 1 + 1 / Λ v) c f f ≤
      (CglobC s K / (Δ : ℝ)) *
        (finNormSq (Ω F L) (Lop F L f) + finInner (Ω F L) f (Lop F L f)) := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by
    by_contra hcon
    have h0 : (Δ : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hsΔ
    linarith
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by
    have : 0 < Δ := by exact_mod_cast hΔpos
    exact_mod_cast this
  have hs0 : (3 : ℝ) ≤ s * (Δ : ℝ) := by linarith
  have hs0pos : (0 : ℝ) < s * (Δ : ℝ) := by linarith
  set N2 := finNormSq (Ω F L) (Lop F L f) with hN2
  set D := finInner (Ω F L) f (Lop F L f) with hD
  have hN2_nn : 0 ≤ N2 := finNormSq_nonneg _ _
  have hD_nn : 0 ≤ D := by
    rw [hD, finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _
  -- Step a: `1/(1 - p_v) ≤ 2`
  have hstep1a :
      ∑ v : V, finE (Ω F L) (fun σ =>
        if (availCard F L σ v : ℝ) < 1 + 1 / Λ v then
          (Qv F L v f σ) ^ 2 / (1 - pInv F L σ v)
        else 0) ≤
      2 * ∑ v : V, finE (Ω F L) (fun σ =>
        if (availCard F L σ v : ℝ) < 1 + 1 / Λ v then (Qv F L v f σ) ^ 2 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← finE_smul]
    refine finE_mono (Ω F L) fun σ hσ => ?_
    split_ifs
    · have hp_le : pInv F L σ v ≤ 1 / (s * (Δ : ℝ)) := pInv_le_inv_s0 hs0pos hL σ v
      have hp_half : pInv F L σ v ≤ 1 / 2 := by
        have h1 : 1 / (s * (Δ : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hs0pos (by norm_num)]
          linarith
        linarith
      have h1sub : (1 / 2 : ℝ) ≤ 1 - pInv F L σ v := by linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg (Qv F L v f σ)]
    · simp
  -- Step b: apply (AV) to `g = Q_v f`
  have hper_v : ∀ v : V,
      finE (Ω F L) (fun σ =>
        if (availCard F L σ v : ℝ) < 1 + 1 / Λ v then (Qv F L v f σ) ^ 2 else 0) ≤
      (K / (Δ : ℝ)) * (∑ u : V, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) +
        finNormSq (Ω F L) (Qv F L v f) / (Δ : ℝ)) := by
    intro v
    have h := hAV v (Qv F L v f)
    rw [finInner_Lop_eq_sum_normSq] at h
    refine le_trans (le_of_eq ?_) h
    refine finE_congr (Ω F L) fun σ _ => ?_
    by_cases hb : (availCard F L σ v : ℝ) < 1 + 1 / Λ v
    · simp [hb]
    · simp [hb]
  have hsum_v := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hper_v v)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
    ← finInner_Lop_eq_sum_normSq] at hsum_v
  -- Step c: bound the double sum
  have hall := sum_all_QuQv_le F L Δ (s * (Δ : ℝ)) hdeg hs0 hL f
  have hTheta := Theta_le F L Δ (s * (Δ : ℝ)) hdeg hs0 hL f
  have h8 : 8 * (Δ : ℝ) / (s * (Δ : ℝ)) = 8 / s := by field_simp
  have h38 : 38 * (Δ : ℝ) / (s * (Δ : ℝ)) = 38 / s := by field_simp
  rw [h8] at hall
  rw [h38] at hTheta
  have hΘnn : 0 ≤ Theta F L f := Theta_nonneg F L f
  have hdouble : ∑ v : V, ∑ u : V, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
      12 * N2 + (1 + 37 / s) * D := by
    have h1 : (3 / 4 : ℝ) * Theta F L f ≤ 12 * N2 + (3 / 4) * ((38 / s) * D) := by
      have := mul_le_mul_of_nonneg_left hTheta (by norm_num : (0 : ℝ) ≤ 3 / 4)
      linarith
    have h2 : (1 + 8 / s) * D + (3 / 4) * ((38 / s) * D) ≤ (1 + 37 / s) * D := by
      have hsD : 0 ≤ D / s := div_nonneg hD_nn hs.le
      have e1 : (1 + 8 / s) * D + (3 / 4) * ((38 / s) * D) = D + (73 / 2) * (D / s) := by
        field_simp; ring
      have e2 : (1 + 37 / s) * D = D + 37 * (D / s) := by field_simp
      rw [e1, e2]; linarith
    linarith
  have hDdiv : D / (Δ : ℝ) ≤ D := div_le_self hD_nn hΔ1
  have hKΔ : 0 ≤ K / (Δ : ℝ) := div_nonneg hK hΔpos.le
  have hfinal :
      2 * ((K / (Δ : ℝ)) * (12 * N2 + (1 + 37 / s) * D + D)) ≤
        (CglobC s K / (Δ : ℝ)) * (N2 + D) := by
    unfold CglobC
    have hsD : 0 ≤ D / s := div_nonneg hD_nn hs.le
    have hsN : 0 ≤ N2 / s := div_nonneg hN2_nn hs.le
    have e1 : 2 * ((K / (Δ : ℝ)) * (12 * N2 + (1 + 37 / s) * D + D)) =
        (K / (Δ : ℝ)) * (24 * N2 + 4 * D + 74 * (D / s)) := by
      field_simp; ring
    have e2 : (K * (28 + 74 / s) / (Δ : ℝ)) * (N2 + D) =
        (K / (Δ : ℝ)) * (28 * N2 + 28 * D + 74 * (N2 / s) + 74 * (D / s)) := by
      field_simp; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) hKΔ
  calc
    ∑ c ∈ colorUniv L,
        McPred F L (fun σ v => (availCard F L σ v : ℝ) < 1 + 1 / Λ v) c f f
      = ∑ v : V, finE (Ω F L) (fun σ =>
          if (availCard F L σ v : ℝ) < 1 + 1 / Λ v then
            (Qv F L v f σ) ^ 2 / (1 - pInv F L σ v)
          else 0) := sum_McPred_eq F L _ f
    _ ≤ 2 * ∑ v : V, finE (Ω F L) (fun σ =>
          if (availCard F L σ v : ℝ) < 1 + 1 / Λ v then (Qv F L v f σ) ^ 2 else 0) := hstep1a
    _ ≤ 2 * ((K / (Δ : ℝ)) *
          (∑ v : V, ∑ u : V, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) + D / (Δ : ℝ))) := by
        linarith
    _ ≤ 2 * ((K / (Δ : ℝ)) * (12 * N2 + (1 + 37 / s) * D + D)) := by
        have := mul_le_mul_of_nonneg_left (add_le_add hdouble hDdiv) hKΔ
        linarith
    _ ≤ (CglobC s K / (Δ : ℝ)) * (N2 + D) := hfinal

lemma CglobC_nonneg {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) : 0 ≤ CglobC s K := by
  unfold CglobC
  have : 0 ≤ 28 + 74 / s := by positivity
  exact mul_nonneg hK this

lemma AconstC_ge {s cm cp K : ℝ} (hs : 0 < s) (hcm : 0 < cm) (hcp : 0 < cp) (hK : 0 ≤ K) :
    4 ≤ AconstC s cm cp K := by
  unfold AconstC
  have h1 : 0 < liftKd s := liftKd_pos hs
  have h2 : 0 < liftKo s := liftKo_pos hs
  have h3 : 0 ≤ liftCbad s cm cp * CglobC s K :=
    mul_nonneg (liftCbad_pos hs hcm hcp).le (CglobC_nonneg hs hK)
  have h4 : 0 < liftC2 s cp := liftC2_pos hs hcp
  have h5 : 0 ≤ 4 / s + 12 / s ^ 2 := by positivity
  have h6 : 0 ≤ (16 + 38 / s) * liftKo s := by positivity
  linarith

/-- **Theorem C, Bochner form.**  Under the hypotheses of Theorem C,
`(θ/20) ⟨f, L_F f⟩ ≤ ‖L_F f‖²` for every `f`. -/
theorem comparison_bochner
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (L : V → Finset C) (Λ : V → ℝ)
    (s cm cp θ K : ℝ)
    (hs : 0 < s) (hcm : 0 < cm) (hcmcp : cm ≤ cp) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K)
    (hΔ : ΔstarC s cm cp θ K ≤ (Δ : ℝ))
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (hΛ : ∀ v, cm / (Δ : ℝ) ≤ Λ v ∧ Λ v ≤ cp / (Δ : ℝ))
    (hHC : HCGap F Λ θ)
    (hAV : AVHyp F L Λ Δ K)
    (f : (V → C) → ℝ) :
    (θ / 20) * finInner (Ω F L) f (Lop F L f) ≤ finNormSq (Ω F L) (Lop F L f) := by
  classical
  have hcp : 0 < cp := lt_of_lt_of_le hcm hcmcp
  have hθsq_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ
  have hA4 : 4 ≤ AconstC s cm cp K := AconstC_ge hs hcm hcp hK
  have hApos : 0 < AconstC s cm cp K := by linarith
  have h16A : 0 ≤ 16 * AconstC s cm cp K / θ ^ 2 := by positivity
  have h4s : 0 < 4 / s := by positivity
  have hΔ4s : 4 / s ≤ (Δ : ℝ) := by unfold ΔstarC at hΔ; linarith
  have hΔA : 16 * AconstC s cm cp K / θ ^ 2 ≤ (Δ : ℝ) := by unfold ΔstarC at hΔ; linarith
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hsΔ : 4 ≤ s * (Δ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hΔ4s hs.le
    rwa [mul_div_cancel₀ _ hs.ne'] at this
  have hΔθsq : 16 * AconstC s cm cp K ≤ θ ^ 2 * (Δ : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hΔA hθsq_pos.le
    rwa [mul_div_cancel₀ _ hθsq_pos.ne'] at h
  have hΔ1_r : (1 : ℝ) ≤ (Δ : ℝ) := by
    have : 0 < Δ := by exact_mod_cast hΔpos
    exact_mod_cast this
  have hs0 : (3 : ℝ) ≤ s * (Δ : ℝ) := by linarith
  have hL2 : ∀ v : V, F.degree v + 2 ≤ (L v).card := by
    intro v
    have hLv := hL v
    have : (F.degree v : ℝ) + 2 ≤ ((L v).card : ℝ) := by linarith
    exact_mod_cast this
  set isBad : (V → C) → V → Prop := fun σ v => (availCard F L σ v : ℝ) < 1 + 1 / Λ v
  set D : ℝ := finInner (Ω F L) f (Lop F L f)
  set N2 : ℝ := finNormSq (Ω F L) (Lop F L f)
  set Sf : ℝ := ∑ c ∈ colorUniv L, finNormSq (Ω F L) (Lc F L c f)
  have hD_nn : 0 ≤ D := by
    dsimp [D]; rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _
  have hN2_nn : 0 ≤ N2 := finNormSq_nonneg _ _
  set Cb : ℝ := liftCbad s cm cp with hCb
  have hCb_pos : 0 < Cb := liftCbad_pos hs hcm hcp
  set Cg : ℝ := CglobC s K with hCg
  have hCg_nn : 0 ≤ Cg := CglobC_nonneg hs hK
  have hKd : 0 < liftKd s := liftKd_pos hs
  have hKo : 0 < liftKo s := liftKo_pos hs
  have hC2 : 0 < liftC2 s cp := liftC2_pos hs hcp
  -- Lemma C2
  obtain ⟨fc, hdisp, hgood0, hbad_fc, hvar_sens⟩ :=
    capped_lift F Δ L Λ s cm cp θ hs hsΔ hdeg hL hcm hcmcp hΛ hθ hθ1 hHC f
  change ∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ) ≤
    (2 / θ) * D at hdisp
  change ∑ c ∈ colorUniv L, McPred F L isBad c (fc c) (fc c) ≤
    (Cb / θ ^ 2) * D at hbad_fc
  change ∑ c ∈ colorUniv L, Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ) ≤
    (liftKd s * D + liftKo s * Theta F L f) / (θ * (Δ : ℝ)) +
    (liftC2 s cp / (θ ^ 2 * (Δ : ℝ) ^ 2)) * D at hvar_sens
  -- Exact per-colour identity
  have hMc_id : ∀ c ∈ colorUniv L,
      Mc F L c f f =
        finInner (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f) -
        Vc F L c (fun σ => f σ - fc c σ) f +
        McPred F L isBad c (fc c) f := by
    intro c hc
    have h1 := finInner_Lc_eq_Mc_add_Vc F L c f f
    have h2 := finInner_Lc_eq_Mc_add_Vc F L c (fc c) f
    have hsplit := McPred_add_not F L isBad c (fc c) f
    have hgood_cross : McPred F L (fun σ v => ¬ isBad σ v) c (fc c) f = 0 :=
      McPred_eq_zero_of_diag_zero F L hL2 (fun σ v => ¬ isBad σ v) c (fc c) f (hgood0 c hc)
    have hsub_inner :
        finInner (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f) =
        finInner (Ω F L) f (Lc F L c f) - finInner (Ω F L) (fc c) (Lc F L c f) := by
      unfold finInner
      rw [← finE_sub]
      refine finE_congr (Ω F L) fun σ _ => by ring
    have hVc_sub := Vc_sub_left F L c f (fc c) f
    linarith
  have hsum_id :
      ∑ c ∈ colorUniv L, Mc F L c f f =
        (∑ c ∈ colorUniv L, finInner (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f)) +
        (∑ c ∈ colorUniv L, -Vc F L c (fun σ => f σ - fc c σ) f) +
        (∑ c ∈ colorUniv L, McPred F L isBad c (fc c) f) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hMc_id c hc]
    ring
  -- Term 1
  have hterm1 :
      ∑ c ∈ colorUniv L, finInner (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f) ≤
        (1 / 4 : ℝ) * D + (2 / θ) * Sf := by
    have hsum_amgm :
        ∑ c ∈ colorUniv L, finInner (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f) ≤
        (1 / (4 * (2 / θ))) *
          (∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ)) +
        (2 / θ) * Sf := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      exact finInner_le_amgm (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f)
        (div_pos (by norm_num) hθ)
    have hcoeff : 1 / (4 * (2 / θ)) = θ / 8 := by field_simp [hθ.ne']; ring
    rw [hcoeff] at hsum_amgm
    have hmul : (θ / 8) *
        (∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ)) ≤ (1 / 4 : ℝ) * D := by
      have := mul_le_mul_of_nonneg_left hdisp (by positivity : 0 ≤ θ / 8)
      have hsimp : (θ / 8) * ((2 / θ) * D) = (1 / 4 : ℝ) * D := by
        field_simp [hθ.ne']; ring
      linarith
    linarith
  -- Term 2
  have hterm2 :
      ∑ c ∈ colorUniv L, -Vc F L c (fun σ => f σ - fc c σ) f ≤
        (1 / 4 : ℝ) * D +
        ∑ c ∈ colorUniv L, Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ) := by
    have h1 :
        ∑ c ∈ colorUniv L, -Vc F L c (fun σ => f σ - fc c σ) f ≤
        (∑ c ∈ colorUniv L, Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ)) +
        (1 / 4 : ℝ) * (∑ c ∈ colorUniv L, Vc F L c f f) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => neg_Vc_le F L hL2 c (fun σ => f σ - fc c σ) f
    have h2 := sum_Vc_le_D F L f
    linarith
  -- Term 3
  have hterm3 :
      ∑ c ∈ colorUniv L, McPred F L isBad c (fc c) f ≤
        (1 / 4 : ℝ) * D +
        (Cb / θ ^ 2) * ∑ c ∈ colorUniv L, McPred F L isBad c f f := by
    have h1 :
        ∑ c ∈ colorUniv L, McPred F L isBad c (fc c) f ≤
        (1 / (4 * (Cb / θ ^ 2))) *
          (∑ c ∈ colorUniv L, McPred F L isBad c (fc c) (fc c)) +
        (Cb / θ ^ 2) * (∑ c ∈ colorUniv L, McPred F L isBad c f f) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ =>
        McPred_le_amgm F L hL2 isBad c (fc c) f (div_pos hCb_pos hθsq_pos)
    have hcoeff_nn : 0 ≤ 1 / (4 * (Cb / θ ^ 2)) := by positivity
    have hmul : (1 / (4 * (Cb / θ ^ 2))) *
        (∑ c ∈ colorUniv L, McPred F L isBad c (fc c) (fc c)) ≤ (1 / 4 : ℝ) * D := by
      have := mul_le_mul_of_nonneg_left hbad_fc hcoeff_nn
      have hsimp : (1 / (4 * (Cb / θ ^ 2))) * ((Cb / θ ^ 2) * D) = (1 / 4 : ℝ) * D := by
        field_simp [hθsq_pos.ne', hCb_pos.ne']
      linarith
    linarith
  have hquarter :
      (1 / 4 : ℝ) * D ≤
        (2 / θ) * Sf +
        (∑ c ∈ colorUniv L, Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ)) +
        (Cb / θ ^ 2) * (∑ c ∈ colorUniv L, McPred F L isBad c f f) := by
    have hD_le := sum_Mc_ge_D F L f
    linarith
  -- Lemma C1 inputs with `s₀ = sΔ`
  have hSf_le : Sf ≤ (1 + 2 / (s * (Δ : ℝ))) * N2 + (50 / (9 * s ^ 2 * (Δ : ℝ))) * D := by
    have h := sum_Lc_normSq_le F L Δ (s * (Δ : ℝ)) hdeg hs0 hL f
    have h2 : 50 * (Δ : ℝ) / (9 * (s * (Δ : ℝ)) ^ 2) = 50 / (9 * s ^ 2 * (Δ : ℝ)) := by
      field_simp [hΔpos.ne', hs.ne']
    rw [h2] at h
    exact h
  have hTheta_le : Theta F L f ≤ 16 * N2 + (38 / s) * D := by
    have h := Theta_le F L Δ (s * (Δ : ℝ)) hdeg hs0 hL f
    have h1 : 38 * (Δ : ℝ) / (s * (Δ : ℝ)) = 38 / s := by field_simp [hΔpos.ne']
    rw [h1] at h
    exact h
  have hbad_f : ∑ c ∈ colorUniv L, McPred F L isBad c f f ≤ (Cg / (Δ : ℝ)) * (N2 + D) :=
    global_bad_energy_of_AV F Δ L Λ s K hs hsΔ hdeg hL hK hAV f
  -- Everything is now a scalar inequality.  Put `ε = 1/(θ² Δ)`; then `A ε ≤ 1/16`.
  set ε : ℝ := 1 / (θ ^ 2 * (Δ : ℝ)) with hε
  have hε_pos : 0 < ε := by positivity
  have hAε : AconstC s cm cp K * ε ≤ 1 / 16 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hθle : θ ^ 2 ≤ θ := by nlinarith only [hθ, hθ1]
  -- `1/(θ Δ) ≤ ε` and `1/(θ² Δ²) ≤ ε`
  have hθΔ : 1 / (θ * (Δ : ℝ)) ≤ ε := by
    rw [hε]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hθle hΔpos.le)
  have hθΔ2 : 1 / (θ ^ 2 * (Δ : ℝ) ^ 2) ≤ ε := by
    rw [hε]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (Δ : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith only [hΔ1_r]
    exact mul_le_mul_of_nonneg_left this hθsq_pos.le
  have hsΔinv : 1 / (s * (Δ : ℝ)) ≤ θ * ε / s := by
    -- `1/(sΔ) = θ/(s θ Δ) ≤ θ ε / s`
    have h1 : 1 / (s * (Δ : ℝ)) = θ * (1 / (θ * (Δ : ℝ))) / s := by
      field_simp [hθ.ne', hs.ne', hΔpos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθΔ hθ.le) hs.le
  -- part 1: `(2/θ) S_f`
  have hpart1 : (2 / θ) * Sf ≤ (2 / θ) * N2 + (4 / s) * ε * N2 + (12 / s ^ 2) * ε * D := by
    have h := mul_le_mul_of_nonneg_left hSf_le (by positivity : 0 ≤ 2 / θ)
    have hN : (2 / θ) * ((2 / (s * (Δ : ℝ))) * N2) ≤ (4 / s) * ε * N2 := by
      have h1 : (2 / θ) * ((2 / (s * (Δ : ℝ))) * N2) = (4 / θ) * (1 / (s * (Δ : ℝ))) * N2 := by
        ring
      have h2 : (4 / θ) * (1 / (s * (Δ : ℝ))) ≤ (4 / θ) * (θ * ε / s) :=
        mul_le_mul_of_nonneg_left hsΔinv (by positivity)
      have h3 : (4 / θ) * (θ * ε / s) = (4 / s) * ε := by field_simp [hθ.ne', hs.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) hN2_nn
    have hDD : (2 / θ) * ((50 / (9 * s ^ 2 * (Δ : ℝ))) * D) ≤ (12 / s ^ 2) * ε * D := by
      have h1 : (2 / θ) * ((50 / (9 * s ^ 2 * (Δ : ℝ))) * D) =
          (100 / (9 * s ^ 2)) * (1 / (θ * (Δ : ℝ))) * D := by
        field_simp [hθ.ne', hs.ne', hΔpos.ne']
        ring
      have h2 : (100 / (9 * s ^ 2)) * (1 / (θ * (Δ : ℝ))) ≤ (12 / s ^ 2) * ε := by
        have ha : (100 / (9 * s ^ 2) : ℝ) ≤ 12 / s ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [sq_nonneg s]
        exact mul_le_mul ha hθΔ (by positivity) (by positivity)
      rw [h1]
      exact mul_le_mul_of_nonneg_right h2 hD_nn
    have hexp : (2 / θ) * ((1 + 2 / (s * (Δ : ℝ))) * N2 + (50 / (9 * s ^ 2 * (Δ : ℝ))) * D) =
        (2 / θ) * N2 + (2 / θ) * ((2 / (s * (Δ : ℝ))) * N2) +
          (2 / θ) * ((50 / (9 * s ^ 2 * (Δ : ℝ))) * D) := by ring
    linarith
  -- part 2: variance sensitivity
  have hpart2 :
      ∑ c ∈ colorUniv L, Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ) ≤
        16 * liftKo s * ε * N2 +
        (liftKd s + (38 / s) * liftKo s + liftC2 s cp) * ε * D := by
    have hnum : liftKd s * D + liftKo s * Theta F L f ≤
        16 * liftKo s * N2 + (liftKd s + (38 / s) * liftKo s) * D := by
      have := mul_le_mul_of_nonneg_left hTheta_le hKo.le
      linarith
    have hnum_nn : 0 ≤ 16 * liftKo s * N2 + (liftKd s + (38 / s) * liftKo s) * D := by
      have : 0 ≤ (38 / s) * liftKo s := by positivity
      have h1 : 0 ≤ 16 * liftKo s * N2 := by positivity
      have h2 : 0 ≤ (liftKd s + (38 / s) * liftKo s) * D := mul_nonneg (by linarith) hD_nn
      linarith
    have h1 : (liftKd s * D + liftKo s * Theta F L f) / (θ * (Δ : ℝ)) ≤
        (16 * liftKo s * N2 + (liftKd s + (38 / s) * liftKo s) * D) * ε := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul hnum hθΔ (by positivity) hnum_nn
    have h2 : (liftC2 s cp / (θ ^ 2 * (Δ : ℝ) ^ 2)) * D ≤ liftC2 s cp * ε * D := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθΔ2 hC2.le) hD_nn
    have hexp : (16 * liftKo s * N2 + (liftKd s + (38 / s) * liftKo s) * D) * ε +
        liftC2 s cp * ε * D =
        16 * liftKo s * ε * N2 + (liftKd s + (38 / s) * liftKo s + liftC2 s cp) * ε * D := by
      ring
    linarith
  -- part 3: bad-vertex energy
  have hpart3 :
      (Cb / θ ^ 2) * (∑ c ∈ colorUniv L, McPred F L isBad c f f) ≤
        Cb * Cg * ε * N2 + Cb * Cg * ε * D := by
    have h := mul_le_mul_of_nonneg_left hbad_f (by positivity : 0 ≤ Cb / θ ^ 2)
    have heq : (Cb / θ ^ 2) * ((Cg / (Δ : ℝ)) * (N2 + D)) =
        Cb * Cg * ε * N2 + Cb * Cg * ε * D := by
      rw [hε]
      field_simp [hθ.ne', hΔpos.ne']
    linarith
  -- Collect coefficients
  have hcollect : (1 / 4 : ℝ) * D ≤
      (2 / θ) * N2 + (4 / s + 16 * liftKo s + Cb * Cg) * ε * N2 +
        (12 / s ^ 2 + liftKd s + (38 / s) * liftKo s + liftC2 s cp + Cb * Cg) * ε * D := by
    have hsum := hquarter.trans (add_le_add (add_le_add hpart1 hpart2) hpart3)
    refine hsum.trans (le_of_eq ?_)
    ring
  have hA_N : 4 / s + 16 * liftKo s + Cb * Cg ≤ AconstC s cm cp K := by
    unfold AconstC
    have h1 : 0 ≤ 12 / s ^ 2 := by positivity
    have h2 : 0 ≤ (38 / s) * liftKo s := by positivity
    have h3 : (16 + 38 / s) * liftKo s = 16 * liftKo s + (38 / s) * liftKo s := by ring
    rw [h3]
    linarith
  have hA_D : 12 / s ^ 2 + liftKd s + (38 / s) * liftKo s + liftC2 s cp + Cb * Cg ≤
      AconstC s cm cp K := by
    unfold AconstC
    have h1 : 0 ≤ 4 / s := by positivity
    have h2 : 0 ≤ 16 * liftKo s := by positivity
    have h3 : (16 + 38 / s) * liftKo s = 16 * liftKo s + (38 / s) * liftKo s := by ring
    rw [h3]
    linarith
  have hN_coeff : (4 / s + 16 * liftKo s + Cb * Cg) * ε ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right hA_N hε_pos.le).trans hAε
  have hD_coeff : (12 / s ^ 2 + liftKd s + (38 / s) * liftKo s + liftC2 s cp + Cb * Cg) * ε ≤
      1 / 16 :=
    (mul_le_mul_of_nonneg_right hA_D hε_pos.le).trans hAε
  have hN_term := mul_le_mul_of_nonneg_right hN_coeff hN2_nn
  have hD_term := mul_le_mul_of_nonneg_right hD_coeff hD_nn
  have h1θ : (1 : ℝ) ≤ 1 / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hclosed : (3 / 16 : ℝ) * D ≤ (2 / θ + 1 / 16) * N2 := by
    linarith only [hcollect, hN_term, hD_term]
  have hclosed' : (1 / 8 : ℝ) * D ≤ (5 / (2 * θ)) * N2 := by
    have hcoef : 2 / θ + 1 / 16 ≤ 5 / (2 * θ) := by
      have e : 5 / (2 * θ) = 2 / θ + (1 / 2) * (1 / θ) := by field_simp [hθ.ne']; ring
      rw [e]; linarith
    have := mul_le_mul_of_nonneg_right hcoef hN2_nn
    linarith only [hclosed, this, hD_nn]
  have hmul := mul_le_mul_of_nonneg_left hclosed' (by positivity : 0 ≤ (2 * θ) / 5)
  have hlhs_simp : (2 * θ) / 5 * ((1 / 8 : ℝ) * D) = (θ / 20) * D := by ring
  have hrhs_simp : (2 * θ) / 5 * ((5 / (2 * θ)) * N2) = N2 := by
    field_simp [hθ.ne']
  linarith only [hmul, hlhs_simp, hrhs_simp]

/-- **Theorem C (comparison theorem).**
Let `s > 0`, `0 < c₋ ≤ c₊`, `θ ∈ (0, 1]`, `K ≥ 0`, and `Δ ≥ ΔstarC s c₋ c₊ θ K`.
Let `F` be a finite simple graph of maximum degree at most `Δ` with lists of surplus `sΔ`, and
let the caps satisfy `c₋/Δ ≤ Λ_v ≤ c₊/Δ`.  Assume

* (HC) `HCGap F Λ θ`: every hard-core measure on an induced subgraph with activities
  `0 < λ_v ≤ Λ_v` has unit-rate gap at least `θ`;
* (AV) `AVHyp F L Λ Δ K`:
  `E_μ[1{a_v < 1 + 1/Λ_v} g²] ≤ (K/Δ)(E(g) + ‖g‖²/Δ)` for every `v` and `g`.

Then `‖L_F f‖² ≥ (θ/20) ⟨f, L_F f⟩` and `⟨f, L_F f⟩ ≥ (θ/20) Var_μ(f)` for all `f`. -/
theorem comparison_theorem
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (L : V → Finset C) (Λ : V → ℝ)
    (s cm cp θ K : ℝ)
    (hs : 0 < s) (hcm : 0 < cm) (hcmcp : cm ≤ cp) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K)
    (hΔ : ΔstarC s cm cp θ K ≤ (Δ : ℝ))
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (hΛ : ∀ v, cm / (Δ : ℝ) ≤ Λ v ∧ Λ v ≤ cp / (Δ : ℝ))
    (hHC : HCGap F Λ θ)
    (hAV : AVHyp F L Λ Δ K) :
    (∀ f : (V → C) → ℝ,
      (θ / 20) * finInner (Ω F L) f (Lop F L f) ≤ finNormSq (Ω F L) (Lop F L f)) ∧
    HasUnitRateGap F L (θ / 20) := by
  have hBochner : ∀ f : (V → C) → ℝ,
      (θ / 20) * finInner (Ω F L) f (Lop F L f) ≤ finNormSq (Ω F L) (Lop F L f) :=
    fun f => comparison_bochner F Δ L Λ s cm cp θ K hs hcm hcmcp hθ hθ1 hK hΔ hdeg hL hΛ hHC hAV f
  refine ⟨hBochner, ?_⟩
  have hcp : 0 < cp := lt_of_lt_of_le hcm hcmcp
  have hA4 : 4 ≤ AconstC s cm cp K := AconstC_ge hs hcm hcp hK
  have h16A : 0 ≤ 16 * AconstC s cm cp K / θ ^ 2 := by positivity
  have hΔ4s : 4 / s ≤ (Δ : ℝ) := by unfold ΔstarC at hΔ; linarith
  have hsΔ : 4 ≤ s * (Δ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hΔ4s hs.le
    rwa [mul_div_cancel₀ _ hs.ne'] at this
  have hL2 : ∀ v : V, F.degree v + 2 ≤ (L v).card := by
    intro v
    have hLv := hL v
    have : (F.degree v : ℝ) + 2 ≤ ((L v).card : ℝ) := by linarith
    exact_mod_cast this
  exact bochner_to_poincare hL2 (by positivity) hBochner

end ComparisonTheorem

end ColoringTriangleFree
