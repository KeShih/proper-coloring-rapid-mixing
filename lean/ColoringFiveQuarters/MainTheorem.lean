import ColoringFiveQuarters.Defs
import ColoringFiveQuarters.Padding
import ColoringFiveQuarters.HardCoreSAW
import ColoringFiveQuarters.HardCoreGap
import ColoringFiveQuarters.Availability
import ColoringFiveQuarters.Escape
import ColoringFiveQuarters.StarOperators
import ColoringFiveQuarters.GhostLift
import ColoringFiveQuarters.Consequences

/-!
# Main Theorem (Theorem A) and Extremality Remark (Remark 5.1)

This file assembles Sections 2–5 of the manuscript into a complete, unconditional proof of
**Theorem A**:

There exist explicit absolute constants `Δ0Param : ℕ` and `κParam : ℝ` (`0 < κParam`) such that
for every integer `Δ ≥ Δ0Param`, every finite simple graph `G = (V, E)` on `n = |V| ≥ 1` vertices
of maximum degree at most `Δ`, and every finite list assignment `L : V → Finset C` satisfying
`|L v| ≥ (5 / 4) Δ` for all `v : V`:
1. **Heat-bath Glauber dynamics**: `Ω(G, L)` has at least `2` proper colorings, the unit-rate
   Laplacian has trivial kernel (`Lop_ker_const`), the uniform measure satisfies the unit-rate
   Poincaré inequality `HasUnitRateGap G L κParam`, and the single-site heat-bath chain is
   reversible PSD with spectral gap `≥ κParam / n` and explicit `L²`-to-`TV` mixing time bound.
2. **Metropolis & lazy Vigoda flip dynamics**: for ordinary `q`-colorings (`q ≥ (5 / 4) Δ`),
   `metropolisKernel G q` and `lazyVigodaKernel G q φ` (`φ_j ∈ [0, 1]`, `φ_1 = 1`) are reversible
   PSD with spectral gaps `≥ κParam / (5 n)` and `≥ κParam / (10 n)`, and `O(n² ln q + n ln(1/ε))`
   mixing times.
3. **Uniform marginals & spectral independence**: every `v : V` and `c ∈ L v` satisfy
   `μ(σ_v = c) ≥ exp(-8) / |L v| > 0`, and the multi-spin pairwise influence matrix `Ψ_μ` has
   real spectrum bounded above by `κParam⁻¹ - 1`.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

section Constants

/-- Static uniform hard-core spectral gap `θ = (3/4) * 20^{-(1 + C_hc)}` from Lemma 2.3. -/
noncomputable def θParam : ℝ := thetaParam C_hc

/-- Absolute unit-rate spectral gap constant `κ = θ / 20` of Theorem A. -/
noncomputable def κParam : ℝ := θParam / 20

/-- Global bad-vertex constant `C_glob = 216 * C_esc + 2`. -/
noncomputable def Cglob : ℝ := 216 * Cesc + 2

/-- Absolute maximum-degree threshold `Δ₀` of Theorem A. -/
noncomputable def Δ0Param : ℕ :=
  max Δ1Param ⌈(20000 / θParam ^ 2) * (Cglob + C2Param + 1)⌉₊

lemma θParam_pos : 0 < θParam := by
  unfold θParam thetaParam
  positivity

lemma θParam_lt_one : θParam < 1 := by
  unfold θParam thetaParam C_hc
  have h1 : (20 : ℝ) ^ (-(1 + (33679 : ℝ))) ≤ 1 := by
    have hpow : (1 : ℝ) ≤ (20 : ℝ) ^ (1 + (33679 : ℝ)) := by
      exact Real.one_le_rpow (by norm_num) (by norm_num)
    rw [Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ hpow
  have h2 : (3 / 4 : ℝ) * (20 : ℝ) ^ (-(1 + (33679 : ℝ))) ≤ (3 / 4 : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  linarith

lemma κParam_pos : 0 < κParam := by
  unfold κParam
  have := θParam_pos
  linarith

lemma κParam_lt_one : κParam < 1 := by
  unfold κParam
  have := θParam_lt_one
  linarith

lemma Cesc_nonneg : 0 ≤ Cesc := by
  unfold Cesc
  exact Nat.cast_nonneg _

lemma Cglob_pos : 0 < Cglob := by
  unfold Cglob
  have := Cesc_nonneg
  linarith

lemma C2Param_pos : 0 < C2Param := by
  unfold C2Param
  norm_num

lemma Δ1Param_le_Δ0Param : Δ1Param ≤ Δ0Param :=
  le_max_left _ _

lemma Δ0Param_lower_real :
    (20000 / θParam ^ 2) * (Cglob + C2Param + 1) ≤ (Δ0Param : ℝ) := by
  have h1 : ⌈(20000 / θParam ^ 2) * (Cglob + C2Param + 1)⌉₊ ≤ Δ0Param := le_max_right _ _
  have h2 : ((⌈(20000 / θParam ^ 2) * (Cglob + C2Param + 1)⌉₊ : ℕ) : ℝ) ≤ (Δ0Param : ℝ) := by
    exact_mod_cast h1
  exact (Nat.le_ceil _).trans h2

end Constants

section PaddedBochner

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Law of total expectation on `Ω F L` with respect to conditioning outside `S_v`:
`finE (Ω F L) H = finE (Ω F L) (fun σ => finE (Ω_S σ) H)`. -/
private lemma finE_tower_cond (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (H : (V → C) → ℝ) :
    finE (Ω F L) H =
      finE (Ω F L) (fun σ =>
        finE ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ w)) H) := by
  unfold finE
  by_cases hΩ : (Ω F L).card = 0
  · simp [hΩ]
  congr 1
  symm
  let fiber : (V → C) → Finset (V → C) := fun σ =>
    (Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ w)
  have hfiber_eq : ∀ σ τ, σ ∈ Ω F L → τ ∈ fiber σ → fiber σ = fiber τ := by
    intro σ τ _ hτ
    have hτ' : ∀ w ∉ S_v, τ w = σ w := (Finset.mem_filter.mp hτ).2
    ext η
    simp only [fiber, Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h w hw; rw [h w hw, hτ' w hw]
    · intro h w hw; rw [h w hw, ← hτ' w hw]
  have hfiber_symm : ∀ σ τ, σ ∈ Ω F L → τ ∈ Ω F L → (τ ∈ fiber σ ↔ σ ∈ fiber τ) := by
    intro σ τ hσ hτ
    simp only [fiber, Finset.mem_filter, hσ, hτ, true_and]
    constructor <;> (intro h w hw; exact (h w hw).symm)
  have hfiber_self : ∀ τ ∈ Ω F L, τ ∈ fiber τ := fun τ hτ =>
    Finset.mem_filter.mpr ⟨hτ, fun _ _ => rfl⟩
  have hstep1 :
      ∑ σ ∈ Ω F L, (∑ τ ∈ fiber σ, H τ) / ((fiber σ).card : ℝ) =
      ∑ σ ∈ Ω F L, ∑ τ ∈ Ω F L,
        if τ ∈ fiber σ then H τ / ((fiber τ).card : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.sum_div]
    rw [← Finset.sum_filter]
    have hfilt : (Ω F L).filter (fun τ => τ ∈ fiber σ) = fiber σ := by
      ext τ
      simp only [Finset.mem_filter, fiber, and_iff_right_iff_imp]
      intro h; exact h.1
    rw [hfilt]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [hfiber_eq σ τ hσ hτ]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hstep2 :
      (∑ σ ∈ Ω F L, if τ ∈ fiber σ then H τ / ((fiber τ).card : ℝ) else 0) =
      ∑ σ ∈ fiber τ, (H τ / ((fiber τ).card : ℝ)) := by
    rw [← Finset.sum_filter]
    have hfilt : (Ω F L).filter (fun σ => τ ∈ fiber σ) = fiber τ := by
      ext σ
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hσ, h⟩; exact (hfiber_symm σ τ hσ hτ).mp h
      · intro h
        have hσ : σ ∈ Ω F L := (Finset.mem_filter.mp h).1
        exact ⟨hσ, (hfiber_symm σ τ hσ hτ).mpr h⟩
    rw [hfilt]
  rw [hstep2, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((fiber τ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨τ, hfiber_self τ hτ⟩
  field_simp [hpos.ne']

/-- Any vertex of degree `< Δ` in a padded graph (`∀ v, 2 ≤ deg v → deg v = Δ`) is never bad
when `Δ ≥ 10` and `|L v| ≥ (5/4) Δ`. -/
private lemma not_bad_of_deg_lt (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 10 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    (L : V → Finset C)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (v : V) (hv : F.degree v ≠ Δ) (σ : V → C) :
    ¬ ((availCard F L σ v : ℝ) < τThresh F Δ v) := by
  have hdeg1 : F.degree v ≤ 1 := by
    by_contra h
    exact hv (hpad v (by omega))
  have hΔpos : 1 ≤ Δ := by omega
  have hΔr : (10 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hRle : Rfactor F Δ v ≤ 1 := (Rfactor_bounds F Δ hΔpos hdeg v).2
  have havail_nat : (L v).card - F.degree v ≤ availCard F L σ v :=
    availCard_ge_sub_degree F L σ v
  have hLge : (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ) := hL v
  have hdle : (F.degree v : ℝ) ≤ 1 := by exact_mod_cast hdeg1
  have hsub_ge : ((L v).card : ℝ) - (F.degree v : ℝ) ≤ (availCard F L σ v : ℝ) := by
    have h1 : F.degree v ≤ (L v).card := by
      have : (F.degree v : ℝ) ≤ ((L v).card : ℝ) := by linarith
      exact_mod_cast this
    have hcast : (((L v).card - F.degree v : ℕ) : ℝ) = ((L v).card : ℝ) - (F.degree v : ℝ) :=
      Nat.cast_sub h1
    rw [← hcast]
    exact_mod_cast havail_nat
  have hτle : τThresh F Δ v ≤ 1 + (Δ : ℝ) / γ₀ := by
    unfold τThresh Λcap
    have hγ : 0 < γ₀ := by norm_num [γ₀]
    have hRpos : 0 < Rfactor F Δ v := by
      have := (Rfactor_bounds F Δ hΔpos hdeg v).1
      linarith
    have hΔp : (0 : ℝ) < (Δ : ℝ) := by linarith
    have heq : 1 / (γ₀ / (Rfactor F Δ v * (Δ : ℝ))) = Rfactor F Δ v * (Δ : ℝ) / γ₀ := by
      field_simp [hγ.ne', hRpos.ne', hΔp.ne']
    rw [heq]
    have hmul : Rfactor F Δ v * (Δ : ℝ) ≤ 1 * (Δ : ℝ) :=
      mul_le_mul_of_nonneg_right hRle (by linarith)
    have hdiv : Rfactor F Δ v * (Δ : ℝ) / γ₀ ≤ (Δ : ℝ) / γ₀ := by
      rw [one_mul] at hmul
      exact div_le_div_of_nonneg_right hmul hγ.le
    linarith
  have hγval : γ₀ = 679 / 250 := rfl
  rw [hγval] at hτle
  linarith

/-- Predicate-restricted analogue of `sum_Mc_eq`:
`∑ c ∈ colorUniv L, McPred F L pred c f f = ∑ v, E[1_{pred σ v} (Q_v f σ)² / (1 - p_v)]`. -/
private lemma sum_McPred_eq (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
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
private lemma EvMinusC_sub (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (c : C) (f g : (V → C) → ℝ) (σ : V → C) :
    EvMinusC F L v c (fun τ => f τ - g τ) σ =
      EvMinusC F L v c f σ - EvMinusC F L v c g σ := by
  unfold EvMinusC
  by_cases h : σ v = c
  · simp only [h, ↓reduceIte, Finset.sum_sub_distrib, sub_div]
  · simp [h]

/-- Linearity of `Vc` in the first argument under subtraction. -/
private lemma Vc_sub_left (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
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
private lemma McPred_eq_zero_of_diag_zero (F : SimpleGraph V) [DecidableRel F.Adj]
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
private lemma neg_Vc_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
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
private lemma McPred_le_amgm (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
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
private lemma finInner_le_amgm {α_ty : Type*} (Ω₀ : Finset α_ty) (g h : α_ty → ℝ)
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

/-- **Step 1 of Section 5 (Global bad-vertex energy on a padded graph `F`).**
For any padded graph `F` with `Δ ≥ Δ1Param`, `∀ v, F.degree v ≤ Δ`, `∀ v, 2 ≤ F.degree v → F.degree v = Δ`,
and `|L v| ≥ (5 / 4) Δ`,
`∑ c ∈ colorUniv L, M_c^{bad}(f) ≤ (Cglob / Δ) * (‖L f‖² + ⟨f, L f⟩)`. -/
theorem global_bad_vertex_energy
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : Δ1Param ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    (L : V → Finset C)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ)
    [∀ σ v, Decidable ((availCard F L σ v : ℝ) < τThresh F Δ v)] :
    ∑ c ∈ colorUniv L,
      McPred F L (fun σ v => (availCard F L σ v : ℝ) < τThresh F Δ v) c f f ≤
      (Cglob / (Δ : ℝ)) * (finNormSq (Ω F L) (Lop F L f) + finInner (Ω F L) f (Lop F L f)) := by
  have hΔ1 : (10 ^ 14 : ℕ) ≤ Δ := hΔ
  have hΔ40k : 40000 ≤ Δ := by omega
  have hΔ10 : 10 ≤ Δ := by omega
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hs0 : (3 : ℝ) ≤ (Δ : ℝ) / 4 := by
    have : (10 ^ 14 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    linarith
  have hL_s0 : ∀ v : V, (F.degree v : ℝ) + (Δ : ℝ) / 4 ≤ ((L v).card : ℝ) := by
    intro v
    have hd : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    have hLv := hL v
    linarith
  -- Step 1a: bound `1 / (1 - p_v) ≤ 2`
  have hstep1a :
      ∑ v : V, finE (Ω F L) (fun σ =>
        if (availCard F L σ v : ℝ) < τThresh F Δ v then
          (Qv F L v f σ) ^ 2 / (1 - pInv F L σ v)
        else 0) ≤
      2 * ∑ v : V, finE (Ω F L) (fun σ =>
        if (availCard F L σ v : ℝ) < τThresh F Δ v then (Qv F L v f σ) ^ 2 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← finE_smul]
    refine finE_mono (Ω F L) fun σ hσ => ?_
    split_ifs
    · have hp_le : pInv F L σ v ≤ 1 / ((Δ : ℝ) / 4) :=
        pInv_le_inv_s0 (by linarith) hL_s0 σ v
      have hp_half : pInv F L σ v ≤ 1 / 2 := by
        have h1 : 1 / ((Δ : ℝ) / 4) ≤ 1 / 2 := by
          have : (10 ^ 14 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      have h1sub : (1 / 2 : ℝ) ≤ 1 - pInv F L σ v := by linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg (Qv F L v f σ)]
    · simp
  -- Step 1b: per-vertex domination via Lemma 3.2 + Lemma 3.3 + tower law
  have hper_v : ∀ v : V,
      finE (Ω F L) (fun σ =>
        if (availCard F L σ v : ℝ) < τThresh F Δ v then (Qv F L v f σ) ^ 2 else 0) ≤
      (Cesc / (Δ : ℝ)) * (∑ i ∈ F.neighborFinset v, finNormSq (Ω F L) (Qv F L i (Qv F L v f))) +
        (1 / (Δ : ℝ)) * finNormSq (Ω F L) (Qv F L v f) := by
    intro v
    by_cases hv : F.degree v = Δ
    · obtain ⟨S_v, hSv_sub, hSv_lo, hSv_deg, hSv_margin⟩ :=
        uniform_availability_margin F L hΔ40k hdeg hL v hv
      have hSv_hi : S_v.card ≤ Δ := by
        calc S_v.card ≤ (F.neighborFinset v).card := Finset.card_le_card hSv_sub
          _ = F.degree v := SimpleGraph.card_neighborFinset_eq_degree (G := F) (v := v)
          _ = Δ := hv
      rw [finE_tower_cond F L S_v]
      have hdom :
          finE (Ω F L) (fun σ_ext =>
            finE ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w))
              (fun τ => if (availCard F L τ v : ℝ) < τThresh F Δ v then (Qv F L v f τ) ^ 2 else 0)) ≤
          finE (Ω F L) (fun σ_ext =>
            (Cesc / (Δ : ℝ)) *
              (∑ i ∈ S_v,
                finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w))
                  (Qv F L i (Qv F L v f))) +
            (1 / (Δ : ℝ)) *
              finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w))
                (Qv F L v f)) := by
        refine finE_mono (Ω F L) fun σ_ext hσ_ext => ?_
        have hslack : ∀ τ ∈ (Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w),
            ∀ i ∈ S_v, sParam * (Δ : ℝ) ≤ (availCard F L τ i : ℝ) := by
          intro τ _ i _
          have h1 := availCard_ge_s0 (by linarith : (0 : ℝ) ≤ (Δ : ℝ) / 4) hL_s0 τ i
          unfold sParam
          linarith
        have hre := rare_event_domination F Δ hΔ L v S_v σ_ext hσ_ext hSv_sub hSv_lo hSv_hi
          hSv_deg hslack (hSv_margin σ_ext hσ_ext) (Qv F L v f)
        dsimp only at hre
        refine le_trans (le_of_eq ?_) hre
        refine finE_congr _ fun τ _ => ?_
        by_cases hbad : (availCard F L τ v : ℝ) < τThresh F Δ v
        · simp [hbad]
        · simp [hbad]
      have hrhs_eq :
          finE (Ω F L) (fun σ_ext =>
            (Cesc / (Δ : ℝ)) *
              (∑ i ∈ S_v,
                finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w))
                  (Qv F L i (Qv F L v f))) +
            (1 / (Δ : ℝ)) *
              finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w))
                (Qv F L v f)) =
          (Cesc / (Δ : ℝ)) * (∑ i ∈ S_v, finNormSq (Ω F L) (Qv F L i (Qv F L v f))) +
            (1 / (Δ : ℝ)) * finNormSq (Ω F L) (Qv F L v f) := by
        rw [finE_add, finE_smul, finE_smul, finE_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold finNormSq finInner
          exact (finE_tower_cond F L S_v _).symm
        · congr 1
          unfold finNormSq finInner
          exact (finE_tower_cond F L S_v _).symm
      have hsub_sum :
          ∑ i ∈ S_v, finNormSq (Ω F L) (Qv F L i (Qv F L v f)) ≤
          ∑ i ∈ F.neighborFinset v, finNormSq (Ω F L) (Qv F L i (Qv F L v f)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSv_sub (fun i _ _ => finNormSq_nonneg _ _)
      have hCesc_nn : 0 ≤ Cesc / (Δ : ℝ) := div_nonneg Cesc_nonneg hΔpos.le
      calc
        finE (Ω F L) (fun σ_ext =>
            finE ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w))
              (fun τ => if (availCard F L τ v : ℝ) < τThresh F Δ v then (Qv F L v f τ) ^ 2 else 0))
            ≤ (Cesc / (Δ : ℝ)) * (∑ i ∈ S_v, finNormSq (Ω F L) (Qv F L i (Qv F L v f))) +
                (1 / (Δ : ℝ)) * finNormSq (Ω F L) (Qv F L v f) := by
              rw [← hrhs_eq]; exact hdom
        _ ≤ (Cesc / (Δ : ℝ)) *
              (∑ i ∈ F.neighborFinset v, finNormSq (Ω F L) (Qv F L i (Qv F L v f))) +
              (1 / (Δ : ℝ)) * finNormSq (Ω F L) (Qv F L v f) := by
            linarith [mul_le_mul_of_nonneg_left hsub_sum hCesc_nn]
    · -- Low-degree vertices (`deg v ≠ Δ`) are never bad
      have hlhs0 : finE (Ω F L) (fun σ =>
          if (availCard F L σ v : ℝ) < τThresh F Δ v then (Qv F L v f σ) ^ 2 else 0) = 0 := by
        have hcongr : finE (Ω F L) (fun σ =>
            if (availCard F L σ v : ℝ) < τThresh F Δ v then (Qv F L v f σ) ^ 2 else 0) =
            finE (Ω F L) (fun _ => 0) :=
          finE_congr (Ω F L) fun σ _ => if_neg (not_bad_of_deg_lt F Δ hΔ10 hdeg hpad L hL v hv σ)
        rw [hcongr]
        simp [finE]
      rw [hlhs0]
      have h1 : 0 ≤ (Cesc / (Δ : ℝ)) *
          (∑ i ∈ F.neighborFinset v, finNormSq (Ω F L) (Qv F L i (Qv F L v f))) :=
        mul_nonneg (div_nonneg Cesc_nonneg hΔpos.le)
          (Finset.sum_nonneg fun i _ => finNormSq_nonneg _ _)
      have h2 : 0 ≤ (1 / (Δ : ℝ)) * finNormSq (Ω F L) (Qv F L v f) :=
        mul_nonneg (div_nonneg zero_le_one hΔpos.le) (finNormSq_nonneg _ _)
      linarith
  -- Step 1c: sum over `v : V`, swap ordered-edge sum, and apply Lemma 4.1(3)-(4)
  have hsum_v := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hper_v v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← finInner_Lop_eq_sum_normSq] at hsum_v
  have hswap :
      ∑ v : V, ∑ i ∈ F.neighborFinset v, finNormSq (Ω F L) (Qv F L i (Qv F L v f)) =
      ∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) := by
    have hrewrite : ∀ g : V → V → ℝ,
        (∑ v : V, ∑ i ∈ F.neighborFinset v, g i v) =
        ∑ v : V, ∑ i : V, if F.Adj v i then g i v else 0 := by
      intro g
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp [SimpleGraph.mem_neighborFinset]
    rw [hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  rw [hswap] at hsum_v
  have hTheta := Theta_le F L Δ ((Δ : ℝ) / 4) hdeg hs0 hL_s0 f
  have hQuQv := sum_adj_QuQv_le F L Δ ((Δ : ℝ) / 4) hdeg hs0 hL_s0 f
  have h38 : 38 * (Δ : ℝ) / ((Δ : ℝ) / 4) = 152 := by field_simp [hΔpos.ne']; ring
  have h8 : 8 * (Δ : ℝ) / ((Δ : ℝ) / 4) = 32 := by field_simp [hΔpos.ne']; ring
  rw [h38] at hTheta
  rw [h8] at hQuQv
  set N2 := finNormSq (Ω F L) (Lop F L f)
  set D := finInner (Ω F L) f (Lop F L f)
  have hN2_nn : 0 ≤ N2 := finNormSq_nonneg _ _
  have hD_nn : 0 ≤ D := by
    dsimp [D]; rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _
  have hQuQv' : ∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
      8 * N2 + 108 * D := by linarith
  have hCesc_nn : 0 ≤ Cesc := Cesc_nonneg
  have hstep1_final :
      2 * ((Cesc / (Δ : ℝ)) * (8 * N2 + 108 * D) + (1 / (Δ : ℝ)) * D) ≤
        (Cglob / (Δ : ℝ)) * (N2 + D) := by
    unfold Cglob
    have hnum : 2 * (Cesc * (8 * N2 + 108 * D) + D) ≤ (216 * Cesc + 2) * (N2 + D) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum hΔpos.le
    calc
      2 * ((Cesc / (Δ : ℝ)) * (8 * N2 + 108 * D) + (1 / (Δ : ℝ)) * D)
          = 2 * (Cesc * (8 * N2 + 108 * D) + D) / (Δ : ℝ) := by ring
      _ ≤ (216 * Cesc + 2) * (N2 + D) / (Δ : ℝ) := hdiv
      _ = ((216 * Cesc + 2) / (Δ : ℝ)) * (N2 + D) := by ring
  calc
    ∑ c ∈ colorUniv L,
        McPred F L (fun σ v => (availCard F L σ v : ℝ) < τThresh F Δ v) c f f
      = ∑ v : V, finE (Ω F L) (fun σ =>
          if (availCard F L σ v : ℝ) < τThresh F Δ v then
            (Qv F L v f σ) ^ 2 / (1 - pInv F L σ v)
          else 0) := sum_McPred_eq F L _ f
    _ ≤ 2 * ∑ v : V, finE (Ω F L) (fun σ =>
          if (availCard F L σ v : ℝ) < τThresh F Δ v then (Qv F L v f σ) ^ 2 else 0) := hstep1a
    _ ≤ 2 * ((Cesc / (Δ : ℝ)) *
          (∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L u (Qv F L v f))) +
          (1 / (Δ : ℝ)) * D) := by linarith
    _ ≤ 2 * ((Cesc / (Δ : ℝ)) * (8 * N2 + 108 * D) + (1 / (Δ : ℝ)) * D) := by
        have := mul_le_mul_of_nonneg_left hQuQv' (div_nonneg hCesc_nn hΔpos.le)
        linarith
    _ ≤ (Cglob / (Δ : ℝ)) * (N2 + D) := hstep1_final

/-- **Step 2 of Section 5 (Quantitative Bochner inequality on a padded graph `F`).**
For every padded graph `F` with `Δ ≥ Δ0Param`, `∀ v, F.degree v ≤ Δ`,
`∀ v, 2 ≤ F.degree v → F.degree v = Δ`, and `|L v| ≥ (5 / 4) Δ`,
every `f : (V → C) → ℝ` satisfies `κParam * ⟨f, L f⟩ ≤ ‖L f‖²`. -/
theorem padded_bochner_inequality
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : Δ0Param ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hpad : ∀ v, 2 ≤ F.degree v → F.degree v = Δ)
    (L : V → Finset C)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card)
    (f : (V → C) → ℝ) :
    κParam * finInner (Ω F L) f (Lop F L f) ≤ finNormSq (Ω F L) (Lop F L f) := by
  classical
  have hΔ1 : Δ1Param ≤ Δ := Δ1Param_le_Δ0Param.trans hΔ
  have hΔ100 : 100 ≤ Δ := by unfold Δ1Param at hΔ1; omega
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ1_r : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hθ_pos : 0 < θParam := θParam_pos
  have hθ_lt1 : θParam < 1 := θParam_lt_one
  have hθsq_pos : 0 < θParam ^ 2 := sq_pos_of_pos hθ_pos
  have hΔ_bound : (20000 / θParam ^ 2) * (Cglob + C2Param + 1) ≤ (Δ : ℝ) :=
    Δ0Param_lower_real.trans (by exact_mod_cast hΔ)
  have hL2 : ∀ v : V, F.degree v + 2 ≤ (L v).card := by
    intro v
    have hd : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    have hLv := hL v
    have h100 : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ100
    have : (F.degree v : ℝ) + 2 ≤ ((L v).card : ℝ) := by linarith
    exact_mod_cast this
  have hs0 : (3 : ℝ) ≤ (Δ : ℝ) / 4 := by
    have : (100 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ100
    linarith
  have hL_s0 : ∀ v : V, (F.degree v : ℝ) + (Δ : ℝ) / 4 ≤ ((L v).card : ℝ) := by
    intro v
    have hd : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    have hLv := hL v
    linarith
  set isBad : (V → C) → V → Prop := fun σ v => (availCard F L σ v : ℝ) < τThresh F Δ v
  set D : ℝ := finInner (Ω F L) f (Lop F L f)
  set N2 : ℝ := finNormSq (Ω F L) (Lop F L f)
  set Sf : ℝ := ∑ c ∈ colorUniv L, finNormSq (Ω F L) (Lc F L c f)
  have hD_nn : 0 ≤ D := by
    dsimp [D]; rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _
  have hN2_nn : 0 ≤ N2 := finNormSq_nonneg _ _
  -- Invoke Lemma 4.2 (GhostLift)
  obtain ⟨fc, hdisp, hgood0, hbad_fc, hvar_sens⟩ :=
    ghost_color_lift F Δ hΔ100 hdeg hpad L hL f
  change ∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ) ≤
    (2 / θParam) * D at hdisp
  change ∑ c ∈ colorUniv L, McPred F L isBad c (fc c) (fc c) ≤
    (120 / θParam ^ 2) * D at hbad_fc
  change ∑ c ∈ colorUniv L, Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ) ≤
    (4 * D + 11 * Theta F L f) / (θParam * (Δ : ℝ)) +
    (C2Param / (θParam ^ 2 * (Δ : ℝ) ^ 2)) * D at hvar_sens
  -- Exact per-color identity: M_c(f, f) = ⟨f - f_c, L_c f⟩ - V_c(f - f_c, f) + M_c^{bad}(f_c, f)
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
  -- Sum over `c ∈ colorUniv L`
  have hsum_id :
      ∑ c ∈ colorUniv L, Mc F L c f f =
        (∑ c ∈ colorUniv L, finInner (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f)) +
        (∑ c ∈ colorUniv L, -Vc F L c (fun σ => f σ - fc c σ) f) +
        (∑ c ∈ colorUniv L, McPred F L isBad c (fc c) f) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hMc_id c hc]
    ring
  -- Term 1 bound: `∑_c ⟨f - f_c, L_c f⟩ ≤ (1/4) D + (2/θ) S_f`
  have hterm1 :
      ∑ c ∈ colorUniv L, finInner (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f) ≤
        (1 / 4 : ℝ) * D + (2 / θParam) * Sf := by
    have hsum_amgm :
        ∑ c ∈ colorUniv L, finInner (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f) ≤
        (1 / (4 * (2 / θParam))) *
          (∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ)) +
        (2 / θParam) * Sf := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      exact finInner_le_amgm (Ω F L) (fun σ => f σ - fc c σ) (Lc F L c f)
        (div_pos (by norm_num) hθ_pos)
    have hcoeff : 1 / (4 * (2 / θParam)) = θParam / 8 := by field_simp [hθ_pos.ne']; ring
    rw [hcoeff] at hsum_amgm
    have hmul : (θParam / 8) *
        (∑ c ∈ colorUniv L, finNormSq (Ω F L) (fun σ => f σ - fc c σ)) ≤ (1 / 4 : ℝ) * D := by
      have := mul_le_mul_of_nonneg_left hdisp (by positivity : 0 ≤ θParam / 8)
      have hsimp : (θParam / 8) * ((2 / θParam) * D) = (1 / 4 : ℝ) * D := by
        field_simp [hθ_pos.ne']; ring
      linarith
    linarith
  -- Term 2 bound: `∑_c (-V_c(f - f_c, f)) ≤ (1/4) D + ∑_c V_c(f - f_c, f - f_c)`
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
  -- Term 3 bound: `∑_c M_c^{bad}(f_c, f) ≤ (1/4) D + (120 / θ²) ∑_c M_c^{bad}(f, f)`
  have hterm3 :
      ∑ c ∈ colorUniv L, McPred F L isBad c (fc c) f ≤
        (1 / 4 : ℝ) * D +
        (120 / θParam ^ 2) * ∑ c ∈ colorUniv L, McPred F L isBad c f f := by
    have h1 :
        ∑ c ∈ colorUniv L, McPred F L isBad c (fc c) f ≤
        (1 / (4 * (120 / θParam ^ 2))) *
          (∑ c ∈ colorUniv L, McPred F L isBad c (fc c) (fc c)) +
        (120 / θParam ^ 2) * (∑ c ∈ colorUniv L, McPred F L isBad c f f) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ =>
        McPred_le_amgm F L hL2 isBad c (fc c) f (div_pos (by norm_num) hθsq_pos)
    have hcoeff : 1 / (4 * (120 / θParam ^ 2)) = θParam ^ 2 / 480 := by
      field_simp [hθsq_pos.ne']; ring
    rw [hcoeff] at h1
    have hmul : (θParam ^ 2 / 480) *
        (∑ c ∈ colorUniv L, McPred F L isBad c (fc c) (fc c)) ≤ (1 / 4 : ℝ) * D := by
      have := mul_le_mul_of_nonneg_left hbad_fc (by positivity : 0 ≤ θParam ^ 2 / 480)
      have hsimp : (θParam ^ 2 / 480) * ((120 / θParam ^ 2) * D) = (1 / 4 : ℝ) * D := by
        field_simp [hθsq_pos.ne']; ring
      linarith
    linarith
  -- Combine into `(1/4) D ≤ (2/θ) S_f + ∑_c V_c(f - f_c) + (120 / θ²) ∑_c M_c^{bad}(f)`
  have hquarter :
      (1 / 4 : ℝ) * D ≤
        (2 / θParam) * Sf +
        (∑ c ∈ colorUniv L, Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ)) +
        (120 / θParam ^ 2) * (∑ c ∈ colorUniv L, McPred F L isBad c f f) := by
    have hD_le := sum_Mc_ge_D F L f
    linarith
  -- Substitute Lemma 4.1(2)–(3), Lemma 4.2, and Step 1 (`global_bad_vertex_energy`)
  have hSf_le : Sf ≤ (1 + 8 / (Δ : ℝ)) * N2 + (800 / (9 * (Δ : ℝ))) * D := by
    have h := sum_Lc_normSq_le F L Δ ((Δ : ℝ) / 4) hdeg hs0 hL_s0 f
    have h1 : 2 / ((Δ : ℝ) / 4) = 8 / (Δ : ℝ) := by field_simp [hΔpos.ne']; ring
    have h2 : 50 * (Δ : ℝ) / (9 * ((Δ : ℝ) / 4) ^ 2) = 800 / (9 * (Δ : ℝ)) := by
      field_simp [hΔpos.ne']; ring
    rw [h1, h2] at h
    exact h
  have hTheta_le : Theta F L f ≤ 16 * N2 + 152 * D := by
    have h := Theta_le F L Δ ((Δ : ℝ) / 4) hdeg hs0 hL_s0 f
    have h1 : 38 * (Δ : ℝ) / ((Δ : ℝ) / 4) = 152 := by field_simp [hΔpos.ne']; ring
    rw [h1] at h
    exact h
  have hbad_f : ∑ c ∈ colorUniv L, McPred F L isBad c f f ≤ (Cglob / (Δ : ℝ)) * (N2 + D) :=
    global_bad_vertex_energy F Δ hΔ1 hdeg hpad L hL f
  have hpart1 :
      (2 / θParam) * Sf ≤
        (2 / θParam + 16 / (θParam * (Δ : ℝ))) * N2 +
        (1600 / (9 * θParam * (Δ : ℝ))) * D := by
    have h := mul_le_mul_of_nonneg_left hSf_le (by positivity : 0 ≤ 2 / θParam)
    have heq :
        (2 / θParam) * ((1 + 8 / (Δ : ℝ)) * N2 + (800 / (9 * (Δ : ℝ))) * D) =
        (2 / θParam + 16 / (θParam * (Δ : ℝ))) * N2 +
        (1600 / (9 * θParam * (Δ : ℝ))) * D := by
      field_simp [hθ_pos.ne', hΔpos.ne']; ring
    linarith
  have hpart2 :
      ∑ c ∈ colorUniv L, Vc F L c (fun σ => f σ - fc c σ) (fun σ => f σ - fc c σ) ≤
        (176 / (θParam * (Δ : ℝ))) * N2 +
        (1676 / (θParam * (Δ : ℝ)) + C2Param / (θParam ^ 2 * (Δ : ℝ) ^ 2)) * D := by
    have hnum : 4 * D + 11 * Theta F L f ≤ 176 * N2 + 1676 * D := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hθ_pos hΔpos).le
    have heq : (176 * N2 + 1676 * D) / (θParam * (Δ : ℝ)) =
        (176 / (θParam * (Δ : ℝ))) * N2 + (1676 / (θParam * (Δ : ℝ))) * D := by ring
    linarith
  have hpart3 :
      (120 / θParam ^ 2) * (∑ c ∈ colorUniv L, McPred F L isBad c f f) ≤
        (120 * Cglob / (θParam ^ 2 * (Δ : ℝ))) * N2 +
        (120 * Cglob / (θParam ^ 2 * (Δ : ℝ))) * D := by
    have h := mul_le_mul_of_nonneg_left hbad_f (by positivity : 0 ≤ 120 / θParam ^ 2)
    have heq : (120 / θParam ^ 2) * ((Cglob / (Δ : ℝ)) * (N2 + D)) =
        (120 * Cglob / (θParam ^ 2 * (Δ : ℝ))) * N2 +
        (120 * Cglob / (θParam ^ 2 * (Δ : ℝ))) * D := by ring
    linarith
  -- Bound the total `D`-coefficient by `1/8` and the total `N2`-coefficient by `5/(2θ)`
  have hΔθsq : 20000 * (Cglob + C2Param + 1) ≤ θParam ^ 2 * (Δ : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hΔ_bound hθsq_pos.le
    have hsimp : θParam ^ 2 * ((20000 / θParam ^ 2) * (Cglob + C2Param + 1)) =
        20000 * (Cglob + C2Param + 1) := by field_simp [hθsq_pos.ne']
    linarith only [h, hsimp]
  have hD_coeff :
      1600 / (9 * θParam * (Δ : ℝ)) + 1676 / (θParam * (Δ : ℝ)) +
      C2Param / (θParam ^ 2 * (Δ : ℝ) ^ 2) + 120 * Cglob / (θParam ^ 2 * (Δ : ℝ)) ≤ 1 / 8 := by
    have hθle : θParam ^ 2 ≤ θParam := by nlinarith only [hθ_pos, hθ_lt1]
    have h1 : 1600 / (9 * θParam * (Δ : ℝ)) ≤ 178 / (θParam ^ 2 * (Δ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hθle, hΔpos, hθ_pos]
    have h2 : 1676 / (θParam * (Δ : ℝ)) ≤ 1676 / (θParam ^ 2 * (Δ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hθle, hΔpos, hθ_pos]
    have h3 : C2Param / (θParam ^ 2 * (Δ : ℝ) ^ 2) ≤ C2Param / (θParam ^ 2 * (Δ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hC2 := C2Param_pos
      have hΔsq : (Δ : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith only [hΔ1_r]
      have hmul : C2Param * (θParam ^ 2 * (Δ : ℝ)) ≤ C2Param * (θParam ^ 2 * (Δ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔsq hθsq_pos.le) hC2.le
      linarith only [hmul]
    have hsum_num :
        178 / (θParam ^ 2 * (Δ : ℝ)) + 1676 / (θParam ^ 2 * (Δ : ℝ)) +
        C2Param / (θParam ^ 2 * (Δ : ℝ)) + 120 * Cglob / (θParam ^ 2 * (Δ : ℝ)) =
        (1854 + C2Param + 120 * Cglob) / (θParam ^ 2 * (Δ : ℝ)) := by ring
    have hle_eigth : (1854 + C2Param + 120 * Cglob) / (θParam ^ 2 * (Δ : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hCg := Cglob_pos
      have hC2 := C2Param_pos
      linarith only [hΔθsq, hCg, hC2]
    linarith only [h1, h2, h3, hsum_num, hle_eigth]
  have hN2_coeff :
      2 / θParam + 16 / (θParam * (Δ : ℝ)) + 176 / (θParam * (Δ : ℝ)) +
      120 * Cglob / (θParam ^ 2 * (Δ : ℝ)) ≤ 5 / (2 * θParam) := by
    have hθle : θParam ^ 2 ≤ θParam := by nlinarith only [hθ_pos, hθ_lt1]
    have h1 : 192 / (θParam * (Δ : ℝ)) ≤ 192 / (θParam ^ 2 * (Δ : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hθle, hΔpos, hθ_pos]
    have herr : (192 + 120 * Cglob) / (θParam ^ 2 * (Δ : ℝ)) ≤ 1 / (2 * θParam) := by
      have hle1 : (192 + 120 * Cglob) / (θParam ^ 2 * (Δ : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hCg := Cglob_pos
        have hC2 := C2Param_pos
        linarith only [hΔθsq, hCg, hC2]
      have hle2 : (1 / 2 : ℝ) ≤ 1 / (2 * θParam) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith only [hθ_lt1]
      linarith only [hle1, hle2]
    have heq : 192 / (θParam ^ 2 * (Δ : ℝ)) + 120 * Cglob / (θParam ^ 2 * (Δ : ℝ)) =
        (192 + 120 * Cglob) / (θParam ^ 2 * (Δ : ℝ)) := by ring
    have h2add : 2 / θParam + 1 / (2 * θParam) = 5 / (2 * θParam) := by
      field_simp [hθ_pos.ne']; ring
    have h16 : 16 / (θParam * (Δ : ℝ)) + 176 / (θParam * (Δ : ℝ)) = 192 / (θParam * (Δ : ℝ)) := by
      ring
    linarith only [h1, herr, heq, h2add, h16]
  -- Final Bochner closure: `(1/8) D ≤ (5 / (2 θ)) N2`, hence `(θ / 20) D ≤ N2`
  have hD_term := mul_le_mul_of_nonneg_right hD_coeff hD_nn
  have hN2_term := mul_le_mul_of_nonneg_right hN2_coeff hN2_nn
  have hclosed : (1 / 8 : ℝ) * D ≤ (5 / (2 * θParam)) * N2 := by
    have hcombine :
        (1 / 4 : ℝ) * D ≤
          (2 / θParam + 16 / (θParam * (Δ : ℝ)) + 176 / (θParam * (Δ : ℝ)) +
            120 * Cglob / (θParam ^ 2 * (Δ : ℝ))) * N2 +
          (1600 / (9 * θParam * (Δ : ℝ)) + 1676 / (θParam * (Δ : ℝ)) +
            C2Param / (θParam ^ 2 * (Δ : ℝ) ^ 2) + 120 * Cglob / (θParam ^ 2 * (Δ : ℝ))) * D := by
      linarith only [hquarter, hpart1, hpart2, hpart3]
    linarith only [hcombine, hD_term, hN2_term]
  have hmul := mul_le_mul_of_nonneg_left hclosed (by positivity : 0 ≤ (2 * θParam) / 5)
  have hlhs_simp : (2 * θParam) / 5 * ((1 / 8 : ℝ) * D) = κParam * D := by
    unfold κParam; ring
  have hrhs_simp : (2 * θParam) / 5 * ((5 / (2 * θParam)) * N2) = N2 := by
    field_simp [hθ_pos.ne']
  linarith only [hmul, hlhs_simp, hrhs_simp]

end PaddedBochner

section TheoremA

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- **Core Unit-Rate Poincaré Inequality of Theorem A.**
For every integer `Δ ≥ Δ0Param`, every finite simple graph `G = (V, E)` of maximum degree at
most `Δ`, and every finite list assignment `L` with `|L v| ≥ (5 / 4) Δ`, the uniform coloring
measure satisfies the unit-rate Poincaré inequality `HasUnitRateGap G L κParam`. -/
theorem theorem_A_unit_rate_gap
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : Δ0Param ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (L : V → Finset C)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) :
    HasUnitRateGap G L κParam := by
  have hΔ1 : Δ1Param ≤ Δ := Δ1Param_le_Δ0Param.trans hΔ
  have hΔ2 : 2 ≤ Δ := by unfold Δ1Param at hΔ1; omega
  have hΔ1_nat : 1 ≤ Δ := by omega
  let F := paddedGraph G Δ
  let LF := paddedList G Δ L
  have hdegF : ∀ x : PaddedVertex G Δ, F.degree x ≤ Δ :=
    paddedGraph_degree_le G Δ hdeg hΔ1_nat
  have hpadF : ∀ x : PaddedVertex G Δ, 2 ≤ F.degree x → F.degree x = Δ := by
    intro x hx
    cases x with
    | inl v => exact paddedGraph_degree_orig G Δ v (hdeg v)
    | inr p =>
      rw [paddedGraph_degree_pendant] at hx
      omega
  have hLF : ∀ x : PaddedVertex G Δ, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (LF x).card :=
    paddedList_card_ge G Δ L hL
  have hLF2 : ∀ x : PaddedVertex G Δ, F.degree x + 2 ≤ (LF x).card := by
    intro x
    have hd : (F.degree x : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdegF x
    have hLx := hLF x
    have hΔr : (10 : ℝ) ≤ (Δ : ℝ) := by unfold Δ1Param at hΔ1; exact_mod_cast (by omega : 10 ≤ Δ)
    have : (F.degree x : ℝ) + 2 ≤ ((LF x).card : ℝ) := by linarith
    exact_mod_cast this
  have hBochner : ∀ g : (PaddedVertex G Δ → C) → ℝ,
      κParam * finInner (Ω F LF) g (Lop F LF g) ≤ finNormSq (Ω F LF) (Lop F LF g) :=
    fun g => padded_bochner_inequality F Δ hΔ hdegF hpadF LF hLF g
  have hgapF : HasUnitRateGap F LF κParam :=
    bochner_to_poincare hLF2 κParam_pos hBochner
  exact padded_poincare_transfer G Δ L hΔ2 hdeg hL κParam hgapF

/-- **Theorem A (Parts 1 & 3 — General List Colorings).**
For every integer `Δ ≥ Δ0Param`, every finite simple graph `G` on `n = |V| ≥ 1` vertices of
maximum degree at most `Δ`, and every finite list assignment `L` with `|L v| ≥ (5 / 4) Δ`:
- (1a) `|Ω(G, L)| ≥ 2` and `Lop G L` has trivial kernel (ergodicity);
- (1b) `HasUnitRateGap G L κParam`, and `heatBathKernel G L` is a reversible PSD chain with
  spectral gap `≥ κParam / n` and explicit `L²`-to-`TV` mixing bound;
- (3a) Uniform marginal lower bound `μ(σ_v = c) ≥ exp(-8) / |L v|` for all `v` and `c ∈ L v`;
- (3b) Multi-spin spectral independence: `D^{1/2} Ψ_μ D^{-1/2}` is symmetric, the quadratic form
  is bounded by `κParam⁻¹ - 1`, and every real or complex eigenvalue of `Ψ_μ` is real and
  at most `κParam⁻¹ - 1`. -/
theorem theorem_A_list_colorings
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (Δ : ℕ) (hΔ : Δ0Param ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (L : V → Finset C)
    (hL : ∀ v, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L v).card) :
    -- (1) Ergodicity, unit-rate Poincaré, heat-bath spectral gap & mixing time
    (2 ≤ (Ω G L).card) ∧
    (∀ f : (V → C) → ℝ, finInner (Ω G L) f (Lop G L f) = 0 →
      ∀ σ ∈ Ω G L, ∀ τ ∈ Ω G L, f σ = f τ) ∧
    HasUnitRateGap G L κParam ∧
    IsRevPSDChain (Ω G L) (heatBathKernel G L) ∧
    HasChainGap (Ω G L) (heatBathKernel G L) (κParam / (Fintype.card V : ℝ)) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ {σ₀ : V → C}, σ₀ ∈ Ω G L → ∀ {t : ℕ},
      ((Fintype.card V : ℝ) / κParam) *
        ((1 / 2 : ℝ) * (∑ v : V, Real.log ((L v).card : ℝ)) + Real.log (1 / (2 * ε))) ≤ (t : ℝ) →
      tvDist (Ω G L) (fun y => markovPow (Ω G L) (heatBathKernel G L) t σ₀ y) ≤ ε) ∧
    -- (3) Uniform marginals & multi-spin spectral independence
    (∀ (v : V) {c : C}, c ∈ L v → Real.exp (-8) / ((L v).card : ℝ) ≤ colorMarg G L v c) ∧
    (multiInfSymm G L).IsSymm ∧
    (∀ w : ColorSite L → ℝ,
      ∑ x : ColorSite L, ∑ y : ColorSite L,
        w x * (colorMarg G L x.1.1 x.1.2 * multiInfMatrix G L x y) * w y ≤
      (1 / κParam - 1) * ∑ x : ColorSite L, colorMarg G L x.1.1 x.1.2 * (w x) ^ 2) ∧
    (∀ (lam : ℝ) (v : ColorSite L → ℝ), v ≠ 0 →
      (multiInfMatrix G L).mulVec v = lam • v → lam ≤ 1 / κParam - 1) ∧
    (∀ (μ_ev : ℂ) (v : ColorSite L → ℂ), v ≠ 0 →
      ((multiInfMatrix G L).map Complex.ofReal).mulVec v = μ_ev • v →
      μ_ev.im = 0 ∧ μ_ev.re ≤ 1 / κParam - 1) := by
  have hΔ1 : Δ1Param ≤ Δ := Δ1Param_le_Δ0Param.trans hΔ
  have hΔ8 : 8 ≤ Δ := by unfold Δ1Param at hΔ1; omega
  have hL2 : ∀ v : V, G.degree v + 2 ≤ (L v).card := by
    intro v
    have hd : (G.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    have hLv := hL v
    have hΔr : (8 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ8
    have : (G.degree v : ℝ) + 2 ≤ ((L v).card : ℝ) := by linarith
    exact_mod_cast this
  have hgap : HasUnitRateGap G L κParam := theorem_A_unit_rate_gap G Δ hΔ hdeg L hL
  obtain ⟨hRev, hChainGap, hMix⟩ := heatBath_chain_gap_and_mixing κParam_pos hgap
  obtain ⟨hSymm, hQuad, hRealEv, hComplexEv⟩ :=
    spectral_independence_of_gap hΔ8 hdeg hL κParam_pos hgap
  exact ⟨Ω_card_ge_two hL2, fun _ hf => Lop_ker_const hL2 hf, hgap, hRev, hChainGap, hMix,
    fun v _ hc => uniform_marginal_lower_bound hΔ8 hdeg hL v hc,
    hSymm, hQuad, hRealEv, hComplexEv⟩

/-- **Theorem A (Part 2 — Proper `q`-Colorings: Heat-Bath, Metropolis & Lazy Vigoda Flip).**
For every integer `Δ ≥ Δ0Param`, every finite simple graph `G` on `n = |V| ≥ 1` vertices of
maximum degree at most `Δ`, every integer `q ≥ (5 / 4) Δ`, and any Vigoda flip parameters
`φ : ℕ → ℝ` with `∀ j, 0 ≤ φ j ∧ φ j ≤ 1` and `φ 1 = 1`:
- Heat-bath Glauber has spectral gap `≥ κParam / n`;
- Metropolis dynamics has spectral gap `≥ κParam / (5 n)`;
- Lazy Vigoda flip dynamics has spectral gap `≥ κParam / (10 n)`;
- All three chains are reversible PSD and mix to TV distance `≤ ε` within
  `(10 n / κParam) * ((n / 2) ln q + ln(1 / (2 ε)))` steps (i.e. `O(n² ln q + n ln(1/ε))`). -/
theorem theorem_A_q_colorings
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (Δ q : ℕ) (hΔ : Δ0Param ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hq : (5 : ℝ) / 4 * (Δ : ℝ) ≤ (q : ℝ))
    (φ : ℕ → ℝ) (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1) (hφ1 : φ 1 = 1) :
    let Ωq := Ω G (unifList q)
    let n : ℝ := (Fintype.card V : ℝ)
    -- Reversible PSD & spectral gaps
    IsRevPSDChain Ωq (heatBathKernel G (unifList q)) ∧
    HasChainGap Ωq (heatBathKernel G (unifList q)) (κParam / n) ∧
    IsRevPSDChain Ωq (metropolisKernel G q) ∧
    HasChainGap Ωq (metropolisKernel G q) (κParam / (5 * n)) ∧
    IsRevPSDChain Ωq (lazyVigodaKernel G q φ) ∧
    HasChainGap Ωq (lazyVigodaKernel G q φ) (κParam / (10 * n)) ∧
    -- Uniform `O(n² ln q + n ln(1/ε))` mixing bound for all three chains
    (∀ {ε : ℝ}, 0 < ε → ∀ {σ₀ : V → ℕ}, σ₀ ∈ Ωq → ∀ {t : ℕ},
      (n / (κParam / 10)) * ((n / 2) * Real.log (q : ℝ) + Real.log (1 / (2 * ε))) ≤ (t : ℝ) →
      tvDist Ωq (fun y => markovPow Ωq (heatBathKernel G (unifList q)) t σ₀ y) ≤ ε ∧
      tvDist Ωq (fun y => markovPow Ωq (metropolisKernel G q) t σ₀ y) ≤ ε ∧
      tvDist Ωq (fun y => markovPow Ωq (lazyVigodaKernel G q φ) t σ₀ y) ≤ ε) := by
  have hΔ1 : Δ1Param ≤ Δ := Δ1Param_le_Δ0Param.trans hΔ
  have hΔpos : 0 < Δ := by unfold Δ1Param at hΔ1; omega
  have hqpos : 0 < q := by
    have h1 : (0 : ℝ) < (q : ℝ) := by
      have : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔpos
      linarith
    exact_mod_cast h1
  have hL : ∀ v : V, (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((unifList q v).card : ℝ) := by
    intro v; simpa [unifList] using hq
  have hgap : HasUnitRateGap G (unifList q) κParam :=
    theorem_A_unit_rate_gap G Δ hΔ hdeg (unifList q) hL
  obtain ⟨hHB_rev, hHB_gap, _⟩ := heatBath_chain_gap_and_mixing κParam_pos hgap
  have hMet_rev : IsRevPSDChain (Ω G (unifList q)) (metropolisKernel G q) :=
    metropolis_isRevPSD hqpos
  have hMet_gap : HasChainGap (Ω G (unifList q)) (metropolisKernel G q)
      (κParam / (5 * (Fintype.card V : ℝ))) :=
    metropolis_gap hΔpos hdeg hq hgap
  have hVig_rev : IsRevPSDChain (Ω G (unifList q)) (lazyVigodaKernel G q φ) :=
    lazyVigoda_isRevPSD hqpos hφ
  have hVig_gap : HasChainGap (Ω G (unifList q)) (lazyVigodaKernel G q φ)
      (κParam / (10 * (Fintype.card V : ℝ))) :=
    lazyVigoda_gap hΔpos hdeg hq hφ hφ1 hgap
  have hκ10_pos : 0 < κParam / 10 := by have := κParam_pos; linarith
  have hHB_gap10 : HasChainGap (Ω G (unifList q)) (heatBathKernel G (unifList q))
      ((κParam / 10) / (Fintype.card V : ℝ)) := by
    intro f
    have h := hHB_gap f
    have hvar_nn : 0 ≤ finVar (Ω G (unifList q)) f := finVar_nonneg _ _
    have hle : (κParam / 10) / (Fintype.card V : ℝ) ≤ κParam / (Fintype.card V : ℝ) := by
      have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hκ := κParam_pos
      rw [div_le_div_iff₀ hn hn]
      nlinarith
    exact (mul_le_mul_of_nonneg_right hle hvar_nn).trans h
  have hMet_gap10 : HasChainGap (Ω G (unifList q)) (metropolisKernel G q)
      ((κParam / 10) / (Fintype.card V : ℝ)) := by
    intro f
    have h := hMet_gap f
    have hvar_nn : 0 ≤ finVar (Ω G (unifList q)) f := finVar_nonneg _ _
    have hle : (κParam / 10) / (Fintype.card V : ℝ) ≤ κParam / (5 * (Fintype.card V : ℝ)) := by
      have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hκ := κParam_pos
      rw [div_le_div_iff₀ hn (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right hle hvar_nn).trans h
  have hVig_gap10 : HasChainGap (Ω G (unifList q)) (lazyVigodaKernel G q φ)
      ((κParam / 10) / (Fintype.card V : ℝ)) := by
    have heq : (κParam / 10) / (Fintype.card V : ℝ) = κParam / (10 * (Fintype.card V : ℝ)) := by
      ring
    rw [heq]
    exact hVig_gap
  refine ⟨hHB_rev, hHB_gap, hMet_rev, hMet_gap, hVig_rev, hVig_gap, ?_⟩
  intro ε hε σ₀ hσ₀ t ht
  exact ⟨
    qColoring_mixing_of_gap hκ10_pos hε hHB_rev hHB_gap10 hσ₀ ht,
    qColoring_mixing_of_gap hκ10_pos hε hMet_rev hMet_gap10 hσ₀ ht,
    qColoring_mixing_of_gap hκ10_pos hε hVig_rev hVig_gap10 hσ₀ ht⟩

end TheoremA

end ColoringFiveQuarters
