import Potts.Hardness.Ports.AsymRegularAux

/-!
# Layer (ii), §4: the deterministic good event and the change of tilt

Helpers for `regular_port_estimate` (PORTS.md §4; 02 lines 49–59), on one configuration
`σ` and one marked tuple `e` satisfying `D_m`. Notation: `dM(s,τ) = Z_H a_H(s,τ)`
(`defMass`), `S_s = Σ_τ dM(s,τ) = Z_H p_H(s)` (`dS`), and the unnormalized error
`E(s,τ) = dM(s,τ) - r_s(τ) S_s` (`dErr`).

* `portGood_of_err`: if `|E| ≤ δ Z_H` everywhere (`δ` small in terms of `b ≤ min_s c_s^m`),
  then the tuple is `PortGood` and `Z_G ≥ (b/2) Z_H` (02 (4)–(5) deterministically; the key
  identity is `W_H(τ) - Z_G T_p(τ) = Σ_s [E(s,τ) - (Σ_τ' w E(s,τ')) c_s^{-m} r_s(τ)]`).
* `bad_le`, `good_ge`: the pointwise change-of-tilt inequalities
  `1_{¬good} Z_G² ≤ 1_D ΣE²/δ² + 1_{¬D} Z_G²` and `(b/2)² (Z_H² - ΣE²/δ²) ≤ Z_G²` on `D`.
* `dErr_sq`: `E(s,τ)² = tF(s,s,τ,τ) - 2 r_s(τ) Σ_τ' tF(s,s,τ,τ')`, where `tF` is the
  summand of `deficient_terminal_ratios` (PORTS §4: the square has expectation `o(1)`).
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports.AsymRegular

noncomputable section

variable {n Δ q m : ℕ} {B : ℝ}

/-- `S_s = Z_H p_H(s) = Σ_τ Z_H a_H(s, τ)`. -/
def dS (F : FinitePhases q) (B : ℝ) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ)
    (s : Fin F.N) : ℝ :=
  ∑ τ : Fin m → Fin q × Fin q, defMass F B σ e s τ

/-- The unnormalized error `Z_H (a_H(s,τ) - p_H(s) r_s(τ))`. -/
def dErr (F : FinitePhases q) (B : ℝ) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ)
    (s : Fin F.N) (τ : Fin m → Fin q × Fin q) : ℝ :=
  defMass F B σ e s τ - F.rTerm s τ * dS F B σ e s

/-- **The deterministic port estimate.** Small errors `|E| ≤ δ Z_H` give `PortGood` and
`Z_G ≥ (b/2) Z_H`. -/
theorem portGood_of_err (F : FinitePhases q) (hq : 2 ≤ q) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hN : 0 < F.N) {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ} (hD : DistinctEnds σ e)
    {b δ ε : ℝ} (hb : 0 < b) (hbc : ∀ s, b ≤ F.c B s ^ m) (hδ : 0 ≤ δ)
    (hδ1 : (F.N : ℝ) * ((q : ℝ) * q) ^ m * δ ≤ b / 2)
    (hδ2 : 2 * δ * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b ≤ ε)
    (hE : ∀ s τ, |dErr F B σ e s τ| ≤ δ * defZ q B σ e) :
    PortGood F B ε σ e ∧ b / 2 * defZ q B σ e ≤ cfgZ q B σ := by
  have he := injective_of_distinctEnds hD
  set ZH := defZ q B σ e with hZH_def
  set ZG := cfgZ q B σ with hZG_def
  have hZH : 0 < ZH := defZ_pos hq hB0 σ e
  have hS : ∑ s, dS F B σ e s = ZH := sum_defMass_eq_defZ F hN σ e
  have hS0 : ∀ s, 0 ≤ dS F B σ e s := fun s =>
    Finset.sum_nonneg fun τ _ => defMass_nonneg F hB0 σ e s τ
  have hcard : ((Fintype.card (Fin m → Fin q × Fin q) : ℕ) : ℝ) = ((q : ℝ) * q) ^ m := by
    simp
  set WE : Fin F.N → ℝ := fun s => ∑ τ : Fin m → Fin q × Fin q, wTerm B τ * dErr F B σ e s τ
    with hWE_def
  have hwE : ∀ s, |WE s| ≤ ((q : ℝ) * q) ^ m * (δ * ZH) := by
    intro s
    calc |WE s| ≤ ∑ τ : Fin m → Fin q × Fin q, |wTerm B τ * dErr F B σ e s τ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ : Fin m → Fin q × Fin q, δ * ZH := Finset.sum_le_sum fun τ _ => by
          rw [abs_mul, abs_of_nonneg (wTerm_nonneg hB0 τ)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (wTerm_le_one hB0 hB1 τ)).trans (hE s τ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hdM : ∀ s τ, defMass F B σ e s τ = F.rTerm s τ * dS F B σ e s + dErr F B σ e s τ :=
    fun s τ => by unfold dErr; ring
  have hg : ∀ s, ∑ τ : Fin m → Fin q × Fin q, wTerm B τ * defMass F B σ e s τ =
      dS F B σ e s * F.c B s ^ m + WE s := by
    intro s
    rw [← sum_wTerm_mul_rTerm (m := m) F s, Finset.mul_sum, hWE_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hdM s τ]; ring
  have hZG : ZG = ∑ s, (dS F B σ e s * F.c B s ^ m + WE s) := by
    rw [hZG_def, cfgZ_eq_sum_wTerm he]
    simp_rw [defW_eq_sum_defMass F hN σ e, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => hg s
  have hWEsum : |∑ s, WE s| ≤ F.N * (((q : ℝ) * q) ^ m * (δ * ZH)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => hwE s).trans
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hmain : b * ZH ≤ ∑ s, dS F B σ e s * F.c B s ^ m := by
    rw [← hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hbc s) (hS0 s)
  have hZG_lb : b / 2 * ZH ≤ ZG := by
    rw [hZG, Finset.sum_add_distrib]
    have h1 := (abs_le.1 hWEsum).1
    have h2 : (F.N : ℝ) * (((q : ℝ) * q) ^ m * (δ * ZH)) ≤ b / 2 * ZH := by
      have := mul_le_mul_of_nonneg_right hδ1 hZH.le
      linarith [this]
    linarith
  have hZGpos : 0 < ZG := lt_of_lt_of_le (by positivity) hZG_lb
  refine ⟨⟨hD, fun τ => ?_⟩, hZG_lb⟩
  have hcinv : ∀ s, (F.c B s)⁻¹ ^ m ≤ b⁻¹ := fun s => by
    rw [inv_pow]; exact inv_anti₀ hb (hbc s)
  have hZGTp : ZG * F.Tp B (gibbsPhase F B σ) m τ =
      ∑ s, (dS F B σ e s * F.rTerm s τ + WE s * (F.c B s)⁻¹ ^ m * F.rTerm s τ) := by
    unfold FinitePhases.Tp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc : F.c B s ^ m * (F.c B s)⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (F.c_pos hq hB0 s).ne', one_pow]
    have hgp := gibbsPhase_mul_cfgZ_eq F σ he hZGpos.ne' s
    rw [hg s] at hgp
    change ZG * (gibbsPhase F B σ s * (F.c B s)⁻¹ ^ m * F.rTerm s τ) = _
    calc ZG * (gibbsPhase F B σ s * (F.c B s)⁻¹ ^ m * F.rTerm s τ)
        = (gibbsPhase F B σ s * ZG) * (F.c B s)⁻¹ ^ m * F.rTerm s τ := by ring
      _ = (dS F B σ e s * F.c B s ^ m + WE s) * (F.c B s)⁻¹ ^ m * F.rTerm s τ := by
          rw [hgp]
      _ = dS F B σ e s * F.rTerm s τ * (F.c B s ^ m * (F.c B s)⁻¹ ^ m) +
            WE s * (F.c B s)⁻¹ ^ m * F.rTerm s τ := by ring
      _ = _ := by rw [hc, mul_one]
  have hdiff : defW B σ e τ - ZG * F.Tp B (gibbsPhase F B σ) m τ =
      ∑ s, (dErr F B σ e s τ - WE s * (F.c B s)⁻¹ ^ m * F.rTerm s τ) := by
    rw [hZGTp, defW_eq_sum_defMass F hN σ e τ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hdM s τ]; ring
  have hbound : |defW B σ e τ - ZG * F.Tp B (gibbsPhase F B σ) m τ| ≤
      F.N * (δ * ZH + ((q : ℝ) * q) ^ m * (δ * ZH) * b⁻¹) := by
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ s ∈ (univ : Finset (Fin F.N)),
        |dErr F B σ e s τ - WE s * (F.c B s)⁻¹ ^ m * F.rTerm s τ| ≤
          δ * ZH + ((q : ℝ) * q) ^ m * (δ * ZH) * b⁻¹ := by
      intro s _
      refine (abs_sub _ _).trans (add_le_add (hE s τ) ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.2 (F.c_pos hq hB0 s).le) m),
        abs_of_nonneg (rTerm_nonneg' F s τ)]
      have h1 := mul_le_mul (hwE s) (hcinv s)
        (pow_nonneg (inv_nonneg.2 (F.c_pos hq hB0 s).le) m) (by positivity)
      have h2 := mul_le_mul h1 (rTerm_le_one F s τ) (rTerm_nonneg' F s τ) (by positivity)
      linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrw : defW B σ e τ / ZG - F.Tp B (gibbsPhase F B σ) m τ =
      (defW B σ e τ - ZG * F.Tp B (gibbsPhase F B σ) m τ) / ZG := by
    field_simp
  rw [hrw, abs_div, abs_of_pos hZGpos, div_le_iff₀ hZGpos]
  refine hbound.trans ?_
  have hε' : F.N * (δ * ZH + ((q : ℝ) * q) ^ m * (δ * ZH) * b⁻¹) =
      (2 * δ * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b) * (b / 2 * ZH) := by
    field_simp
  rw [hε']
  have hX : 0 ≤ 2 * δ * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b := by positivity
  calc _ ≤ ε * (b / 2 * ZH) := mul_le_mul_of_nonneg_right hδ2 (by positivity)
    _ ≤ ε * ZG := mul_le_mul_of_nonneg_left hZG_lb (hX.trans hδ2)

/-! ### Pointwise bounds on one configuration -/

/-- One large error forces `Z_H² < Σ E² / δ²`. -/
theorem defZ_sq_lt_of_bigErr (F : FinitePhases q) {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ}
    {δ : ℝ} (hδ : 0 < δ) (hZH : 0 ≤ defZ q B σ e)
    (h : ¬ ∀ s τ, |dErr F B σ e s τ| ≤ δ * defZ q B σ e) :
    defZ q B σ e ^ 2 < (∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2) / δ ^ 2 := by
  push Not at h
  obtain ⟨s, τ, hlt⟩ := h
  rw [lt_div_iff₀ (by positivity)]
  have h1 : (δ * defZ q B σ e) ^ 2 < dErr F B σ e s τ ^ 2 := by
    rw [← sq_abs (dErr F B σ e s τ)]
    exact pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
  have h2 : dErr F B σ e s τ ^ 2 ≤ ∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2 :=
    (Finset.single_le_sum (f := fun τ => dErr F B σ e s τ ^ 2) (fun τ _ => sq_nonneg _)
      (mem_univ τ)).trans (Finset.single_le_sum
        (f := fun s => ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2)
        (fun s _ => Finset.sum_nonneg fun τ _ => sq_nonneg _) (mem_univ s))
  nlinarith

/-- `1_{¬good} Z_G² ≤ 1_D ΣE²/δ² + 1_{¬D} Z_G²`. -/
theorem bad_le (F : FinitePhases q) (hq : 2 ≤ q) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hN : 0 < F.N) {b δ ε : ℝ} (hb : 0 < b) (hbc : ∀ s, b ≤ F.c B s ^ m) (hδ : 0 < δ)
    (hδ1 : (F.N : ℝ) * ((q : ℝ) * q) ^ m * δ ≤ b / 2)
    (hδ2 : 2 * δ * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b ≤ ε)
    (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) :
    (if PortGood F B ε σ e then 0 else cfgZ q B σ ^ 2) ≤
      (if DistinctEnds σ e then
        (∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2) / δ ^ 2 else 0) +
      (if DistinctEnds σ e then 0 else cfgZ q B σ ^ 2) := by
  by_cases hD : DistinctEnds σ e
  · rw [if_pos hD, if_pos hD, add_zero]
    by_cases hE : ∀ s τ, |dErr F B σ e s τ| ≤ δ * defZ q B σ e
    · rw [if_pos (portGood_of_err F hq hB0 hB1 hN hD hb hbc hδ.le hδ1 hδ2 hE).1]
      positivity
    · have h1 := defZ_sq_lt_of_bigErr F hδ (defZ_pos hq hB0 σ e).le hE
      have h2 := cfgZ_le_defZ (q := q) (σ := σ) hB0 hB1 (injective_of_distinctEnds hD)
      have h3 := cfgZ_nonneg' (q := q) hB0 σ
      split_ifs
      · positivity
      · nlinarith
  · have hP : ¬ PortGood F B ε σ e := fun hP => hD hP.1
    rw [if_neg hP, if_neg hD, if_neg hD, zero_add]

/-- On `D_m`: `(b/2)² (Z_H² - ΣE²/δ²) ≤ Z_G²`. -/
theorem good_ge (F : FinitePhases q) (hq : 2 ≤ q) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hN : 0 < F.N) {b δ ε : ℝ} (hb : 0 < b) (hbc : ∀ s, b ≤ F.c B s ^ m) (hδ : 0 < δ)
    (hδ1 : (F.N : ℝ) * ((q : ℝ) * q) ^ m * δ ≤ b / 2)
    (hδ2 : 2 * δ * F.N * (1 + ((q : ℝ) * q) ^ m / b) / b ≤ ε)
    {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ} (hD : DistinctEnds σ e) :
    (b / 2) ^ 2 * (defZ q B σ e ^ 2 -
      (∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2) / δ ^ 2) ≤ cfgZ q B σ ^ 2 := by
  have hZH := defZ_pos hq hB0 σ e
  by_cases hE : ∀ s τ, |dErr F B σ e s τ| ≤ δ * defZ q B σ e
  · have h1 := (portGood_of_err F hq hB0 hB1 hN hD hb hbc hδ.le hδ1 hδ2 hE).2
    have h2 : 0 ≤ (∑ s, ∑ τ : Fin m → Fin q × Fin q, dErr F B σ e s τ ^ 2) / δ ^ 2 := by
      positivity
    have h3 : (b / 2 * defZ q B σ e) ^ 2 ≤ cfgZ q B σ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  · have h1 := defZ_sq_lt_of_bigErr F hδ hZH.le hE
    have h3 : 0 ≤ cfgZ q B σ ^ 2 := sq_nonneg _
    nlinarith

/-! ### The diagonal second-moment identity -/

/-- The summand of `deficient_terminal_ratios`. -/
def tF (F : FinitePhases q) (B : ℝ) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ)
    (s t : Fin F.N) (τ τ' : Fin m → Fin q × Fin q) : ℝ :=
  defMass F B σ e s τ * defMass F B σ e t τ' -
    (∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
      defMass F B σ e s τ₁ * defMass F B σ e t τ₂) * (F.rTerm s τ * F.rTerm t τ')

/-- `E(s,τ)² = tF(s,s,τ,τ) - 2 r_s(τ) Σ_τ' tF(s,s,τ,τ')` (uses `Σ_τ r_s(τ) = 1`). -/
theorem dErr_sq (F : FinitePhases q) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ)
    (s : Fin F.N) (τ : Fin m → Fin q × Fin q) :
    dErr F B σ e s τ ^ 2 =
      tF F B σ e s s τ τ -
        2 * F.rTerm s τ * ∑ τ' : Fin m → Fin q × Fin q, tF F B σ e s s τ τ' := by
  have hSS : ∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
      defMass F B σ e s τ₁ * defMass F B σ e s τ₂ = dS F B σ e s * dS F B σ e s := by
    unfold dS; rw [Finset.sum_mul_sum]
  have hsum : ∑ τ' : Fin m → Fin q × Fin q, tF F B σ e s s τ τ' =
      defMass F B σ e s τ * dS F B σ e s - dS F B σ e s * dS F B σ e s * F.rTerm s τ := by
    unfold tF
    rw [hSS, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_rTerm_eq_one F s]
    unfold dS; ring
  rw [hsum]
  unfold tF dErr
  rw [hSS]
  ring

/-- Linearity of `g ↦ Σ_a Σ_b 1_P g` over finite sums. -/
theorem sum_ite_finsum_comm {α β ι : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    (t : Finset ι) (g : ι → α → β → ℝ) :
    ∑ a, ∑ b, (if P a b then ∑ i ∈ t, g i a b else 0) =
      ∑ i ∈ t, ∑ a, ∑ b, (if P a b then g i a b else 0) := by
  have h : ∀ a b, (if P a b then ∑ i ∈ t, g i a b else 0) =
      ∑ i ∈ t, (if P a b then g i a b else 0) := by
    intro a b; split_ifs <;> simp
  simp_rw [h]
  calc ∑ a, ∑ b, ∑ i ∈ t, (if P a b then g i a b else 0)
      = ∑ a, ∑ i ∈ t, ∑ b, (if P a b then g i a b else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Linearity of `g ↦ Σ_a Σ_b 1_P g` for `g - c h`. -/
theorem sum_ite_sub_const_mul {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    (g h : α → β → ℝ) (c : ℝ) :
    ∑ a, ∑ b, (if P a b then g a b - c * h a b else 0) =
      ∑ a, ∑ b, (if P a b then g a b else 0) -
        c * ∑ a, ∑ b, (if P a b then h a b else 0) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

end

end Potts.Hardness.Ports.AsymRegular
