import ColoringTriangleFree.PressureTilt

/-!
# Theorem P (pressure bound): the covariance estimate (Step 2, first half)

This file fixes the tilt parameters `u_i ∈ (0, 1 - ε]`, `w_i ∈ (0, W₀]`,
`z_i = w_i/(1 + u_i y_i)` (the hypotheses are collected in the structure `TiltHyp`) and proves
pointwise facts about `1_i`, `φ_i`, `ϑ_i`, and the covariance estimate
`⟪(Y - μ) Ỹ⟫ ≥ ∑_i w_i z_i ⟪1_i⟫ - errors` (`TiltHyp.cov_bound`), where
`Y = ∑_i w_i 1_i`, `Ỹ = ∑_i z_i ϑ_i` and `⟪T⟫ = E[f² ∑_{c ∈ Γ} W T]`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Pointwise

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

lemma tInd_nonneg (i : V) (σ : V → C) (c : C) : 0 ≤ tInd i σ c := by
  unfold tInd; split_ifs <;> norm_num

lemma tInd_le_one (i : V) (σ : V → C) (c : C) : tInd i σ c ≤ 1 := by
  unfold tInd; split_ifs <;> norm_num

lemma tInd_sq (i : V) (σ : V → C) (c : C) : tInd i σ c * tInd i σ c = tInd i σ c := by
  unfold tInd; split_ifs <;> norm_num

lemma tPhi_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) {u : V → ℝ}
    {i : V} (hu : 0 ≤ u i) {σ : V → C} (ha : (1 : ℝ) ≤ (availCard F L σ i : ℝ)) (c : C) :
    0 ≤ tPhi F L u i σ c := by
  unfold tPhi
  split_ifs
  · exact div_nonneg hu (by linarith)
  · exact le_rfl

lemma tPhi_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) {u : V → ℝ}
    {i : V} (hu : 0 ≤ u i) {σ : V → C} {a₀ : ℝ} (ha2 : 2 ≤ a₀)
    (ha : a₀ ≤ (availCard F L σ i : ℝ)) (c : C) :
    tPhi F L u i σ c ≤ u i * (2 / a₀) := by
  unfold tPhi
  have ha0 : 0 < a₀ := by linarith
  split_ifs
  · have h1 : a₀ / 2 ≤ (availCard F L σ i : ℝ) - 1 + u i := by linarith
    have h2 : u i / ((availCard F L σ i : ℝ) - 1 + u i) ≤ u i / (a₀ / 2) :=
      div_le_div_of_nonneg_left hu (by linarith) h1
    have h3 : u i / (a₀ / 2) = u i * (2 / a₀) := by
      field_simp
    linarith
  · exact mul_nonneg hu (div_nonneg zero_le_two ha0.le)

lemma tPhi_le_good (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) {u : V → ℝ}
    {j : V} (hu : 0 ≤ u j) {σ : V → C} {B : ℝ} (hB : 0 < B)
    (ha : 1 + B ≤ (availCard F L σ j : ℝ)) (c : C) :
    tPhi F L u j σ c ≤ u j / B := by
  unfold tPhi
  split_ifs
  · exact div_le_div_of_nonneg_left hu hB (by linarith)
  · exact div_nonneg hu hB.le

lemma tInd_mul_tInd_adj {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) {i j : V} (hij : F.Adj i j) (c : C) :
    tInd i σ c * tInd j σ c = 0 := by
  rw [mem_Ω_iff] at hσ
  unfold tInd
  by_cases hi : σ i = c
  · have hj : σ j ≠ c := fun hj => hσ.2 i j hij (hi.trans hj.symm)
    rw [if_neg hj, mul_zero]
  · rw [if_neg hi, zero_mul]

lemma tInd_mul_tPhi_adj {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (u : V → ℝ) {σ : V → C} {i j : V} (hij : F.Adj i j) (c : C) :
    tInd i σ c * tPhi F L u j σ c = 0 := by
  unfold tInd tPhi
  by_cases hi : σ i = c
  · have hc : c ∉ avail F L σ j := by
      intro hc
      rw [avail, Finset.mem_filter] at hc
      exact hc.2 i hij.symm hi
    rw [if_neg hc, mul_zero]
  · rw [if_neg hi, zero_mul]

lemma tTheta_mul_adj {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (u : V → ℝ) {σ : V → C} (hσ : σ ∈ Ω F L) {i j : V} (hij : F.Adj i j) (c : C) :
    tTheta F L u i σ c * tTheta F L u j σ c = tPhi F L u i σ c * tPhi F L u j σ c := by
  unfold tTheta
  have h1 := tInd_mul_tInd_adj hσ hij c
  have h2 := tInd_mul_tPhi_adj (L := L) u (σ := σ) hij c
  have h3 := tInd_mul_tPhi_adj (L := L) u (σ := σ) hij.symm c
  linear_combination h1 - h2 - h3

private lemma nat_mul_pow_le (N : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (N : ℝ) * (1 - ε) ^ N ≤ 1 / ε := by
  have h1 : 1 + (N : ℝ) * ε ≤ (1 + ε) ^ N := one_add_mul_le_pow (by linarith) N
  have h0 : 0 ≤ (1 - ε) ^ N := pow_nonneg (by linarith) N
  have h2 : (1 - ε) ^ N * (1 + ε) ^ N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : (1 - ε) ^ N * (1 + (N : ℝ) * ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 h0).trans h2
  rw [le_div_iff₀ hε]
  nlinarith

/-- `n ∏ u^{1} ≤ 1/ε` when all `u_j ≤ 1 - ε`. -/
lemma tW_mul_sum_tInd_le {Y' : Finset V} {u : V → ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hu0 : ∀ j ∈ Y', 0 ≤ u j) (hu1 : ∀ j ∈ Y', u j ≤ 1 - ε) (σ : V → C) (c : C) :
    tW Y' u σ c * ∑ j ∈ Y', tInd j σ c ≤ 1 / ε := by
  have hsum : ∑ j ∈ Y', tInd j σ c = ((Y'.filter (fun j => σ j = c)).card : ℝ) := by
    unfold tInd
    exact Finset.sum_boole _ _
  have hprod : tW Y' u σ c ≤ (1 - ε) ^ (Y'.filter (fun j => σ j = c)).card := by
    unfold tW
    calc ∏ j ∈ Y', (if σ j = c then u j else 1)
        ≤ ∏ j ∈ Y', (if σ j = c then (1 - ε) else 1) := by
          refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
          · split_ifs
            · exact hu0 j hj
            · exact zero_le_one
          · split_ifs
            · exact hu1 j hj
            · exact le_rfl
      _ = (1 - ε) ^ (Y'.filter (fun j => σ j = c)).card := by
          rw [← Finset.prod_filter, Finset.prod_const]
  rw [hsum]
  calc tW Y' u σ c * ((Y'.filter (fun j => σ j = c)).card : ℝ)
      ≤ (1 - ε) ^ (Y'.filter (fun j => σ j = c)).card *
          ((Y'.filter (fun j => σ j = c)).card : ℝ) :=
        mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
    _ = ((Y'.filter (fun j => σ j = c)).card : ℝ) *
          (1 - ε) ^ (Y'.filter (fun j => σ j = c)).card := mul_comm _ _
    _ ≤ 1 / ε := nat_mul_pow_le _ hε hε1

lemma finNormSq_eq_finE_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    finNormSq S f = finE S (fun σ => f σ ^ 2) := by
  unfold finNormSq finInner
  exact finE_congr S fun σ _ => (sq (f σ)).symm

/-- `⟪1_i⟫ ≤ ‖f‖²`: each site carries one colour. -/
lemma pairE_tInd_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (X : Finset V) (Γ : (V → C) → Finset C) (f : (V → C) → ℝ) {u : V → ℝ}
    (hu0 : ∀ i ∈ X, 0 ≤ u i) (hu1 : ∀ i ∈ X, u i ≤ 1) (i : V) :
    pairE (Ω F L) Γ (tM X f u) (tInd i) ≤ finNormSq (Ω F L) f := by
  rw [finNormSq_eq_finE_sq]
  unfold pairE
  refine finE_mono _ fun σ _ => ?_
  calc ∑ c ∈ Γ σ, tM X f u σ c * tInd i σ c
      ≤ ∑ c ∈ Γ σ, (if σ i = c then f σ ^ 2 else 0) := by
        refine Finset.sum_le_sum fun c _ => ?_
        unfold tM tInd
        split_ifs
        · rw [mul_one]
          have := tW_le_one hu0 hu1 σ c
          nlinarith [sq_nonneg (f σ)]
        · rw [mul_zero]
    _ = if σ i ∈ Γ σ then f σ ^ 2 else 0 := Finset.sum_ite_eq _ _ _
    _ ≤ f σ ^ 2 := by split_ifs; exacts [le_rfl, sq_nonneg _]

/-- `⟪B⟫ ≤ |Γ| E[B f²]` for a nonnegative function `B` of the colouring. -/
lemma pairE_fun_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (X : Finset V) (Γ : (V → C) → Finset C) (f : (V → C) → ℝ) {u : V → ℝ}
    (hu0 : ∀ i ∈ X, 0 ≤ u i) (hu1 : ∀ i ∈ X, u i ≤ 1) {Mn : ℕ}
    (hΓ : ∀ σ ∈ Ω F L, (Γ σ).card = Mn) (B : (V → C) → ℝ) (hB : ∀ σ, 0 ≤ B σ) :
    pairE (Ω F L) Γ (tM X f u) (fun σ _ => B σ) ≤
      (Mn : ℝ) * finE (Ω F L) (fun σ => B σ * f σ ^ 2) := by
  rw [← finE_smul]
  unfold pairE
  refine finE_mono _ fun σ hσ => ?_
  calc ∑ c ∈ Γ σ, tM X f u σ c * B σ ≤ ∑ _c ∈ Γ σ, B σ * f σ ^ 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        unfold tM
        have h1 := tW_le_one hu0 hu1 σ c
        have h2 : 0 ≤ f σ ^ 2 * B σ := mul_nonneg (sq_nonneg _) (hB σ)
        nlinarith
    _ = (Mn : ℝ) * (B σ * f σ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, hΓ σ hσ]

end Pointwise

section Cov

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The standing hypotheses on the tilt at a fixed `r ∈ [ε, 1 - ε]`. -/
structure TiltHyp (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Δ : ℕ)
    (X : Finset V) (Γ : (V → C) → Finset C) (f : (V → C) → ℝ) (u w z y b : V → ℝ)
    (ℓ : V → V → ℝ) (s ε W₀ Y₀ K C₀ ϰ α : ℝ) (Mn : ℕ) : Prop where
  hs : 0 < s
  hε : 0 < ε
  hε1 : ε ≤ 1
  hα : 0 < α
  hW₀ : 0 ≤ W₀
  hY₀ : 0 ≤ Y₀
  hK : 0 ≤ K
  hC₀ : 0 ≤ C₀
  hϰ : 0 ≤ ϰ
  hΔ : 2 ≤ s * (Δ : ℝ)
  hk : X.card ≤ Δ
  hav : ∀ σ ∈ Ω F L, ∀ i ∈ X, s * (Δ : ℝ) ≤ (availCard F L σ i : ℝ)
  hΓinv : ∀ σ ∈ Ω F L, ∀ i ∈ X, ∀ b ∈ avail F L σ i, Γ (recolor σ i b) = Γ σ
  hΓcard : ∀ σ ∈ Ω F L, (Γ σ).card = Mn
  hu0 : ∀ i ∈ X, 0 < u i
  hu1 : ∀ i ∈ X, u i ≤ 1 - ε
  hw0 : ∀ i ∈ X, 0 < w i
  hwW : ∀ i ∈ X, w i ≤ W₀
  hz0 : ∀ i ∈ X, 0 < z i
  hz : ∀ i ∈ X, z i * (1 + u i * y i) = w i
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
  hS : s * (Δ : ℝ) * finNormSq (Ω F L) f ≤ pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1)
  hMS : (Mn : ℝ) * finNormSq (Ω F L) f ≤
    (1 + 1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1)

/-- `Y = ∑_i w_i 1_i`. -/
noncomputable def tY (X : Finset V) (w : V → ℝ) (σ : V → C) (c : C) : ℝ :=
  ∑ i ∈ X, w i * tInd i σ c

/-- `Ỹ = ∑_i z_i ϑ_i`. -/
noncomputable def tYt (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (X : Finset V) (u z : V → ℝ) (σ : V → C) (c : C) : ℝ :=
  ∑ i ∈ X, z i * tTheta F L u i σ c

variable {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C} {Δ : ℕ}
  {X : Finset V} {Γ : (V → C) → Finset C} {f : (V → C) → ℝ} {u w z y b : V → ℝ}
  {ℓ : V → V → ℝ} {s ε W₀ Y₀ K C₀ ϰ α : ℝ} {Mn : ℕ}

namespace TiltHyp

variable (h : TiltHyp F L Δ X Γ f u w z y b ℓ s ε W₀ Y₀ K C₀ ϰ α Mn)
include h

lemma Δpos : (0 : ℝ) < (Δ : ℝ) := by
  have h1 := h.hΔ
  have h2 := h.hs
  by_contra hc
  push Not at hc
  nlinarith

lemma sΔpos : 0 < s * (Δ : ℝ) := by linarith [h.hΔ]

lemma kΔ : (X.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast h.hk

lemma u_nonneg : ∀ i ∈ X, 0 ≤ u i := fun i hi => (h.hu0 i hi).le

lemma u_le_one : ∀ i ∈ X, u i ≤ 1 := fun i hi => by linarith [h.hu1 i hi, h.hε]

lemma av2 {σ : V → C} (hσ : σ ∈ Ω F L) {i : V} (hi : i ∈ X) :
    (2 : ℝ) ≤ (availCard F L σ i : ℝ) := le_trans h.hΔ (h.hav σ hσ i hi)

lemma z_le_w {i : V} (hi : i ∈ X) : z i ≤ w i := by
  have h1 := h.hz i hi
  have h2 : 0 ≤ z i * (u i * y i) :=
    mul_nonneg (h.hz0 i hi).le (mul_nonneg (h.hu0 i hi).le (h.hy0 i hi))
  nlinarith

lemma z_le_W {i : V} (hi : i ∈ X) : z i ≤ W₀ := (h.z_le_w hi).trans (h.hwW i hi)

lemma zw_le {i : V} (hi : i ∈ X) : z i * w i ≤ W₀ ^ 2 := by
  rw [sq]
  exact mul_le_mul (h.z_le_W hi) (h.hwW i hi) (h.hw0 i hi).le h.hW₀

lemma zz_le {i : V} (hi : i ∈ X) : z i * z i ≤ W₀ ^ 2 := by
  rw [sq]
  exact mul_le_mul (h.z_le_W hi) (h.z_le_W hi) (h.hz0 i hi).le h.hW₀

lemma m_nonneg : ∀ σ ∈ Ω F L, ∀ c ∈ Γ σ, 0 ≤ tM X f u σ c :=
  fun σ _ c _ => tM_nonneg h.u_nonneg f σ c

lemma phi_nonneg {σ : V → C} (hσ : σ ∈ Ω F L) {i : V} (hi : i ∈ X) (c : C) :
    0 ≤ tPhi F L u i σ c :=
  tPhi_nonneg F L (h.u_nonneg i hi) (by linarith [h.av2 hσ hi]) c

lemma phi_le {σ : V → C} (hσ : σ ∈ Ω F L) {i : V} (hi : i ∈ X) (c : C) :
    tPhi F L u i σ c ≤ 2 / (s * (Δ : ℝ)) := by
  have h1 := tPhi_le F L (h.u_nonneg i hi) h.hΔ (h.hav σ hσ i hi) c
  have h2 : 0 ≤ 2 / (s * (Δ : ℝ)) := div_nonneg zero_le_two h.sΔpos.le
  have h3 : u i * (2 / (s * (Δ : ℝ))) ≤ 1 * (2 / (s * (Δ : ℝ))) :=
    mul_le_mul_of_nonneg_right (h.u_le_one i hi) h2
  linarith

/-- `∑_i φ_i ≤ 2/s`. -/
lemma sum_phi_le {σ : V → C} (hσ : σ ∈ Ω F L) (c : C) :
    ∑ i ∈ X, tPhi F L u i σ c ≤ 2 / s := by
  calc ∑ i ∈ X, tPhi F L u i σ c ≤ ∑ _i ∈ X, 2 / (s * (Δ : ℝ)) :=
        Finset.sum_le_sum fun i hi => h.phi_le hσ hi c
    _ = (X.card : ℝ) * (2 / (s * (Δ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Δ : ℝ) * (2 / (s * (Δ : ℝ))) :=
        mul_le_mul_of_nonneg_right h.kΔ (div_nonneg zero_le_two h.sΔpos.le)
    _ = 2 / s := by
        have := h.Δpos.ne'
        have := h.hs.ne'
        field_simp

lemma S_pos : 0 < pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) :=
  lt_of_lt_of_le (mul_pos h.sΔpos h.hZ) h.hS

/-- `∑_i ⟪1_i⟫ ≤ |X| ‖f‖² ≤ S/s`. -/
lemma sum_ind_le :
    ∑ i ∈ X, pairE (Ω F L) Γ (tM X f u) (tInd i) ≤
      (1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  have h1 : ∑ i ∈ X, pairE (Ω F L) Γ (tM X f u) (tInd i) ≤
      (X.card : ℝ) * finNormSq (Ω F L) f := by
    calc _ ≤ ∑ _i ∈ X, finNormSq (Ω F L) f :=
          Finset.sum_le_sum fun i _ => pairE_tInd_le F L X Γ f h.u_nonneg h.u_le_one i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (X.card : ℝ) * finNormSq (Ω F L) f ≤ (Δ : ℝ) * finNormSq (Ω F L) f :=
    mul_le_mul_of_nonneg_right h.kΔ h.hZ.le
  have h3 : (Δ : ℝ) * finNormSq (Ω F L) f ≤
      (1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
    have h4 := mul_le_mul_of_nonneg_left h.hS (one_div_pos.mpr h.hs).le
    have h5 : 1 / s * (s * (Δ : ℝ) * finNormSq (Ω F L) f) = (Δ : ℝ) * finNormSq (Ω F L) f := by
      have := h.hs.ne'
      field_simp
    linarith
  linarith

lemma ind_nonneg (i : V) : 0 ≤ pairE (Ω F L) Γ (tM X f u) (tInd i) :=
  pairE_nonneg _ _ h.m_nonneg fun σ _ c _ => tInd_nonneg i σ c

lemma pairE_tY :
    pairE (Ω F L) Γ (tM X f u) (tY X w) = ∑ i ∈ X, w i * pairE (Ω F L) Γ (tM X f u) (tInd i) := by
  unfold tY
  rw [pairE_sum]
  exact Finset.sum_congr rfl fun i _ => pairE_smul _ _ _ _ _

lemma pairE_tY_nonneg : 0 ≤ pairE (Ω F L) Γ (tM X f u) (tY X w) := by
  rw [h.pairE_tY]
  exact Finset.sum_nonneg fun i hi => mul_nonneg (h.hw0 i hi).le (h.ind_nonneg i)

lemma pairE_tY_le :
    pairE (Ω F L) Γ (tM X f u) (tY X w) ≤
      (W₀ / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  rw [h.pairE_tY]
  calc ∑ i ∈ X, w i * pairE (Ω F L) Γ (tM X f u) (tInd i)
      ≤ ∑ i ∈ X, W₀ * pairE (Ω F L) Γ (tM X f u) (tInd i) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h.hwW i hi) (h.ind_nonneg i)
    _ = W₀ * ∑ i ∈ X, pairE (Ω F L) Γ (tM X f u) (tInd i) := by rw [Finset.mul_sum]
    _ ≤ W₀ * ((1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1)) :=
        mul_le_mul_of_nonneg_left h.sum_ind_le h.hW₀
    _ = _ := by ring

/-- `∑_i z_i w_i ⟪1_i φ_i⟫ ≤ W₀² (2/(s²Δ)) S`. -/
lemma sum_ind_phi_le :
    ∑ i ∈ X, z i * w i *
        pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c) ≤
      W₀ ^ 2 * (2 / (s ^ 2 * (Δ : ℝ))) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  have h2 : 0 ≤ 2 / (s * (Δ : ℝ)) := div_nonneg zero_le_two h.sΔpos.le
  have hterm : ∀ i ∈ X, z i * w i *
        pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c) ≤
      W₀ ^ 2 * (2 / (s * (Δ : ℝ))) * pairE (Ω F L) Γ (tM X f u) (tInd i) := by
    intro i hi
    have h3 : pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c) ≤
        (2 / (s * (Δ : ℝ))) * pairE (Ω F L) Γ (tM X f u) (tInd i) := by
      rw [← pairE_smul]
      refine pairE_mono _ _ h.m_nonneg fun σ hσ c _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h.phi_le hσ hi c) (tInd_nonneg i σ c)
    have h4 : 0 ≤ pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c) :=
      pairE_nonneg _ _ h.m_nonneg fun σ hσ c _ =>
        mul_nonneg (tInd_nonneg i σ c) (h.phi_nonneg hσ hi c)
    have h5 : 0 ≤ z i * w i := mul_nonneg (h.hz0 i hi).le (h.hw0 i hi).le
    calc z i * w i * pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c)
        ≤ W₀ ^ 2 * pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c) :=
          mul_le_mul_of_nonneg_right (h.zw_le hi) h4
      _ ≤ W₀ ^ 2 * ((2 / (s * (Δ : ℝ))) * pairE (Ω F L) Γ (tM X f u) (tInd i)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ X, W₀ ^ 2 * (2 / (s * (Δ : ℝ))) * pairE (Ω F L) Γ (tM X f u) (tInd i) :=
        Finset.sum_le_sum hterm
    _ = W₀ ^ 2 * (2 / (s * (Δ : ℝ))) * ∑ i ∈ X, pairE (Ω F L) Γ (tM X f u) (tInd i) := by
        rw [Finset.mul_sum]
    _ ≤ W₀ ^ 2 * (2 / (s * (Δ : ℝ))) *
          ((1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1)) :=
        mul_le_mul_of_nonneg_left h.sum_ind_le (mul_nonneg (sq_nonneg _) h2)
    _ = _ := by
        have := h.Δpos.ne'
        have := h.hs.ne'
        field_simp

/-- **Covariance estimate** (Step 2, first half): for `0 ≤ μ ≤ W₀/s`,
`⟪(Y - μ) Ỹ⟫ ≥ ∑_i z_i w_i ⟪1_i⟫ - W₀² (2/(s²Δ)) S - W₀² (1/ε + 1/s) cen`. -/
lemma cov_bound {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ W₀ / s) :
    ∑ i ∈ X, z i * w i * pairE (Ω F L) Γ (tM X f u) (tInd i) -
        W₀ ^ 2 * (2 / (s ^ 2 * (Δ : ℝ))) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) -
        W₀ ^ 2 * (1 / ε + 1 / s) * cenErr F L X f α ≤
      pairE (Ω F L) Γ (tM X f u) (fun σ c => (tY X w σ c - μ) * tYt F L X u z σ c) := by
  classical
  let Vf : V → (V → C) → C → ℝ := fun i σ c =>
    z i * (∑ j ∈ X.erase i, w j * tInd j σ c - μ)
  -- pointwise decomposition
  have hdecomp : ∀ σ ∈ Ω F L, ∀ c ∈ Γ σ, (tY X w σ c - μ) * tYt F L X u z σ c =
      ∑ i ∈ X, (z i * w i * (tInd i σ c - tInd i σ c * tPhi F L u i σ c) +
        tTheta F L u i σ c * Vf i σ c) := by
    intro σ _ c _
    unfold tYt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hY : tY X w σ c = w i * tInd i σ c + ∑ j ∈ X.erase i, w j * tInd j σ c := by
      unfold tY
      exact (Finset.add_sum_erase X (fun j => w j * tInd j σ c) hi).symm
    rw [hY]
    show _ = z i * w i * (tInd i σ c - tInd i σ c * tPhi F L u i σ c) +
      tTheta F L u i σ c * (z i * (∑ j ∈ X.erase i, w j * tInd j σ c - μ))
    unfold tTheta
    linear_combination (z i * w i) * tInd_sq i σ c
  have hsplit : pairE (Ω F L) Γ (tM X f u) (fun σ c => (tY X w σ c - μ) * tYt F L X u z σ c) =
      ∑ i ∈ X, z i * w i * (pairE (Ω F L) Γ (tM X f u) (tInd i) -
          pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c)) +
        ∑ i ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * Vf i σ c) := by
    rw [pairE_congr _ _ _ hdecomp, pairE_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairE_add, pairE_smul, pairE_sub]
  -- the centring term
  have hK0 : 0 ≤ W₀ ^ 2 * (1 / ε + 1 / s) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (one_div_pos.mpr h.hε).le (one_div_pos.mpr h.hs).le)
  have hcen := center_sum F L X Γ f u h.hΓinv h.u_nonneg h.u_le_one
    (fun σ hσ i hi => h.av2 hσ hi) Vf
    (by
      intro i hi σ hσ b hb c
      show z i * (∑ j ∈ X.erase i, w j * tInd j (recolor σ i b) c - μ) =
        z i * (∑ j ∈ X.erase i, w j * tInd j σ c - μ)
      have : ∑ j ∈ X.erase i, w j * tInd j (recolor σ i b) c =
          ∑ j ∈ X.erase i, w j * tInd j σ c :=
        Finset.sum_congr rfl fun j hj => by
          rw [tInd_recolor_ne (Finset.ne_of_mem_erase hj)]
      rw [this])
    hK0
    (by
      intro i hi σ hσ c hc
      have hW0 : 0 ≤ tW (X.erase i) u σ c :=
        tW_nonneg (fun j hj => h.u_nonneg j (Finset.mem_of_mem_erase hj)) σ c
      have hW1 : tW (X.erase i) u σ c ≤ 1 :=
        tW_le_one (fun j hj => h.u_nonneg j (Finset.mem_of_mem_erase hj))
          (fun j hj => h.u_le_one j (Finset.mem_of_mem_erase hj)) σ c
      have hn := tW_mul_sum_tInd_le (Y' := X.erase i) (u := u) h.hε h.hε1
        (fun j hj => h.u_nonneg j (Finset.mem_of_mem_erase hj))
        (fun j hj => h.hu1 j (Finset.mem_of_mem_erase hj)) σ c
      have hR0 : 0 ≤ ∑ j ∈ X.erase i, w j * tInd j σ c :=
        Finset.sum_nonneg fun j hj =>
          mul_nonneg (h.hw0 j (Finset.mem_of_mem_erase hj)).le (tInd_nonneg j σ c)
      have hRle : ∑ j ∈ X.erase i, w j * tInd j σ c ≤ W₀ * ∑ j ∈ X.erase i, tInd j σ c := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (h.hwW j (Finset.mem_of_mem_erase hj)) (tInd_nonneg j σ c)
      have hn0 : 0 ≤ ∑ j ∈ X.erase i, tInd j σ c :=
        Finset.sum_nonneg fun j _ => tInd_nonneg j σ c
      have habs : |∑ j ∈ X.erase i, w j * tInd j σ c - μ| ≤
          W₀ * ∑ j ∈ X.erase i, tInd j σ c + μ := by
        rw [abs_le]
        constructor <;> nlinarith [mul_nonneg h.hW₀ hn0]
      show |z i * (∑ j ∈ X.erase i, w j * tInd j σ c - μ) * tW (X.erase i) u σ c| ≤ _
      rw [abs_mul, abs_mul, abs_of_nonneg (h.hz0 i hi).le, abs_of_nonneg hW0]
      have hzW := h.z_le_W hi
      have hz0 := (h.hz0 i hi).le
      have hμW : μ * tW (X.erase i) u σ c ≤ W₀ / s :=
        (mul_le_of_le_one_right hμ0 hW1).trans hμ
      have hWn : W₀ * (tW (X.erase i) u σ c * ∑ j ∈ X.erase i, tInd j σ c) ≤ W₀ * (1 / ε) :=
        mul_le_mul_of_nonneg_left hn h.hW₀
      have hinner : |∑ j ∈ X.erase i, w j * tInd j σ c - μ| * tW (X.erase i) u σ c ≤
          W₀ * (1 / ε) + W₀ / s := by
        calc _ ≤ (W₀ * ∑ j ∈ X.erase i, tInd j σ c + μ) * tW (X.erase i) u σ c :=
              mul_le_mul_of_nonneg_right habs hW0
          _ = W₀ * (tW (X.erase i) u σ c * ∑ j ∈ X.erase i, tInd j σ c) +
                μ * tW (X.erase i) u σ c := by ring
          _ ≤ _ := add_le_add hWn hμW
      have hinner0 : 0 ≤ |∑ j ∈ X.erase i, w j * tInd j σ c - μ| * tW (X.erase i) u σ c :=
        mul_nonneg (abs_nonneg _) hW0
      calc z i * |∑ j ∈ X.erase i, w j * tInd j σ c - μ| * tW (X.erase i) u σ c
          = z i * (|∑ j ∈ X.erase i, w j * tInd j σ c - μ| * tW (X.erase i) u σ c) := by ring
        _ ≤ W₀ * (W₀ * (1 / ε) + W₀ / s) := mul_le_mul hzW hinner hinner0 h.hW₀
        _ = W₀ ^ 2 * (1 / ε + 1 / s) := by ring)
    h.hα
  have hcen' := (abs_le.mp hcen).1
  have hphi := h.sum_ind_phi_le
  rw [hsplit]
  have e : ∑ i ∈ X, z i * w i * (pairE (Ω F L) Γ (tM X f u) (tInd i) -
          pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c)) =
      ∑ i ∈ X, z i * w i * pairE (Ω F L) Γ (tM X f u) (tInd i) -
        ∑ i ∈ X, z i * w i *
          pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c * tPhi F L u i σ c) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  linarith

end TiltHyp

end Cov

end ColoringTriangleFree
