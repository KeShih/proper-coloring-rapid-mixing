import ColoringTriangleFree.PressureCov

/-!
# Theorem P (pressure bound): the variance estimate and near convexity (Steps 2 and 3)

* `TiltHyp.varT_bound`: `⟪Ỹ²⟫ ≤ ∑_i z_i w_i ⟪1_i⟫ + errors`;
* `TiltHyp.near_convex`: `⟪Y²⟫ S - ⟪Y⟫² ≥ (∑_i z_i w_i ⟪1_i⟫) S - η S²` with the explicit
  error `η = etaErr s ε W₀ Y₀ K C₀ ϰ α Δ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Scalars

/-- AM-GM with reciprocal weights. -/
private lemma two_mul_le_recip {a b c c' : ℝ} (hc : 0 < c) (hcc : c * c' = 1) :
    2 * (a * b) ≤ a * a * c + b * b * c' := by
  have h1 : (a * a * c + b * b * c') * c = a ^ 2 * c ^ 2 + b ^ 2 := by
    linear_combination b ^ 2 * hcc
  have h2 : 2 * (a * b) * c ≤ (a * a * c + b * b * c') * c := by
    rw [h1]
    nlinarith [sq_nonneg (a * c - b)]
  exact le_of_mul_le_mul_right h2 hc

/-- The estimate of one edge term. -/
private lemma edge_term_le {zi ui uj l φi φj g β t W2 K : ℝ}
    (hzz : zi * zi ≤ W2) (hui0 : 0 < ui) (hui1 : ui ≤ 1) (huj : 0 < uj)
    (hl0 : 0 < l) (hlK : l ≤ K) (hφi : 0 ≤ φi) (hφj : φj ≤ uj * (g + β * t))
    (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    zi * zi * (ui * l / uj) * φi * φj ≤ zi * zi * ui * φi * (l * g) + W2 * K * t * φi * β := by
  have hcoef : 0 ≤ zi * zi * (ui * l / uj) * φi :=
    mul_nonneg (mul_nonneg (mul_self_nonneg _)
      (div_nonneg (mul_nonneg hui0.le hl0.le) huj.le)) hφi
  have h1 : zi * zi * (ui * l / uj) * φi * φj ≤
      zi * zi * (ui * l / uj) * φi * (uj * (g + β * t)) :=
    mul_le_mul_of_nonneg_left hφj hcoef
  have h2 : zi * zi * (ui * l / uj) * φi * (uj * (g + β * t)) =
      zi * zi * ui * φi * (l * g) + (zi * zi * (ui * l)) * (t * φi * β) := by
    field_simp
  have hW2 : 0 ≤ W2 := le_trans (mul_self_nonneg zi) hzz
  have h3 : zi * zi * (ui * l) ≤ W2 * K := by
    have h4 : ui * l ≤ K := by nlinarith
    exact mul_le_mul hzz h4 (mul_nonneg hui0.le hl0.le) hW2
  have h5 : 0 ≤ t * φi * β := mul_nonneg (mul_nonneg ht hφi) hβ
  have h6 := mul_le_mul_of_nonneg_right h3 h5
  nlinarith

end Scalars

section Var

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The indicator of the bad event `{a_j < 1 + b_j Δ}`. -/
noncomputable def badI (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Δ : ℕ)
    (b : V → ℝ) (j : V) (σ : V → C) : ℝ :=
  if (availCard F L σ j : ℝ) < 1 + b j * (Δ : ℝ) then 1 else 0

lemma badI_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Δ : ℕ)
    (b : V → ℝ) (j : V) (σ : V → C) : 0 ≤ badI F L Δ b j σ := by
  unfold badI; split_ifs <;> norm_num

/-- The error term of the near-convexity estimate. -/
noncomputable def etaErr (s ε W₀ Y₀ K C₀ ϰ α : ℝ) (Δ : ℕ) : ℝ :=
  W₀ ^ 2 * (8 / (s ^ 2 * (Δ : ℝ)) +
    K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) +
    (3 / ε + 4 / s + Y₀) * ((2 / s) * (ϰ / α + 2 * α)))

variable {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C} {Δ : ℕ}
  {X : Finset V} {Γ : (V → C) → Finset C} {f : (V → C) → ℝ} {u w z y b : V → ℝ}
  {ℓ : V → V → ℝ} {s ε W₀ Y₀ K C₀ ϰ α : ℝ} {Mn : ℕ}

namespace TiltHyp

variable (h : TiltHyp F L Δ X Γ f u w z y b ℓ s ε W₀ Y₀ K C₀ ϰ α Mn)
include h

/-- `φ_j ≤ u_j (1/(Δ b_j) + 1{bad_j} 2/(sΔ))`. -/
lemma phi_le_bad {σ : V → C} (hσ : σ ∈ Ω F L) {j : V} (hj : j ∈ X) (c : C) :
    tPhi F L u j σ c ≤
      u j * (1 / ((Δ : ℝ) * b j) + badI F L Δ b j σ * (2 / (s * (Δ : ℝ)))) := by
  have hu := h.u_nonneg j hj
  have hbΔ : 0 < (Δ : ℝ) * b j := mul_pos h.Δpos (h.hb j hj)
  have h2 : 0 ≤ 2 / (s * (Δ : ℝ)) := div_nonneg zero_le_two h.sΔpos.le
  unfold badI
  by_cases hbad : (availCard F L σ j : ℝ) < 1 + b j * (Δ : ℝ)
  · rw [if_pos hbad, one_mul]
    have h1 := tPhi_le F L hu h.hΔ (h.hav σ hσ j hj) c
    have h3 : 0 ≤ u j * (1 / ((Δ : ℝ) * b j)) := mul_nonneg hu (one_div_pos.mpr hbΔ).le
    rw [mul_add]
    linarith
  · rw [if_neg hbad, zero_mul, add_zero]
    push Not at hbad
    have h1 := tPhi_le_good F L hu (B := b j * (Δ : ℝ)) (by rw [mul_comm]; exact hbΔ) hbad c
    have e : u j / (b j * (Δ : ℝ)) = u j * (1 / ((Δ : ℝ) * b j)) := by
      rw [mul_comm (b j)]; ring
    linarith

/-- The total weight of the bad events. -/
lemma sum_bad_le :
    ∑ j ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ _ => badI F L Δ b j σ) ≤
      (Δ : ℝ) * (C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * (1 + 1 / s)) *
        pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  have hc : 0 ≤ C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) :=
    mul_nonneg h.hC₀ (add_nonneg h.hϰ (by positivity))
  have hterm : ∀ j ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ _ => badI F L Δ b j σ) ≤
      (C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * (1 + 1 / s)) *
        pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
    intro j hj
    have h1 := pairE_fun_le F L X Γ f h.u_nonneg h.u_le_one h.hΓcard
      (badI F L Δ b j) (badI_nonneg F L Δ b j)
    have h2 : finE (Ω F L) (fun σ => badI F L Δ b j σ * f σ ^ 2) =
        finE (Ω F L) (fun σ =>
          if (availCard F L σ j : ℝ) < 1 + b j * (Δ : ℝ) then (f σ) ^ 2 else 0) := by
      refine finE_congr _ fun σ _ => ?_
      unfold badI
      split_ifs
      · rw [one_mul]
      · rw [zero_mul]
    rw [h2] at h1
    have h3 := h.hadm j hj
    have h4 : (Mn : ℝ) * finE (Ω F L) (fun σ =>
          if (availCard F L σ j : ℝ) < 1 + b j * (Δ : ℝ) then (f σ) ^ 2 else 0) ≤
        (Mn : ℝ) * (C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * finNormSq (Ω F L) f) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    have h5 : C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * ((Mn : ℝ) * finNormSq (Ω F L) f) ≤
        C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) *
          ((1 + 1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1)) :=
      mul_le_mul_of_nonneg_left h.hMS hc
    calc _ ≤ _ := h1
      _ ≤ _ := h4
      _ = C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * ((Mn : ℝ) * finNormSq (Ω F L) f) := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  have hpos : 0 ≤ (C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * (1 + 1 / s)) *
        pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) :=
    mul_nonneg (mul_nonneg hc (add_nonneg zero_le_one (one_div_pos.mpr h.hs).le)) h.S_pos.le
  calc _ ≤ ∑ _j ∈ X, (C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * (1 + 1 / s)) *
        pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := Finset.sum_le_sum hterm
    _ = (X.card : ℝ) * ((C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * (1 + 1 / s)) *
        pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Δ : ℝ) * ((C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * (1 + 1 / s)) *
        pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1)) :=
        mul_le_mul_of_nonneg_right h.kΔ hpos
    _ = _ := by ring

/-- The edge terms, pointwise. -/
lemma edge_pointwise {σ : V → C} (hσ : σ ∈ Ω F L) (c : C) :
    ∑ i ∈ X, ∑ j ∈ X,
        (if F.Adj i j then z i * z j * (tPhi F L u i σ c * tPhi F L u j σ c) else 0) ≤
      ∑ i ∈ X, z i * z i * u i * y i * tPhi F L u i σ c +
        W₀ ^ 2 * K * (4 / (s ^ 2 * (Δ : ℝ))) * ∑ j ∈ X, badI F L Δ b j σ := by
  classical
  let φ : V → ℝ := fun i => tPhi F L u i σ c
  let β : V → ℝ := fun j => badI F L Δ b j σ
  let T1 : V → V → ℝ := fun i j =>
    if F.Adj i j then z i * z i * (u i * ℓ i j / u j) * φ i * φ j else 0
  have hφ0 : ∀ i ∈ X, 0 ≤ φ i := fun i hi => h.phi_nonneg hσ hi c
  have hβ0 : ∀ j, 0 ≤ β j := fun j => badI_nonneg F L Δ b j σ
  have ht : 0 ≤ 2 / (s * (Δ : ℝ)) := div_nonneg zero_le_two h.sΔpos.le
  -- (a) symmetrisation
  have ha : ∀ i ∈ X, ∀ j ∈ X,
      (if F.Adj i j then z i * z j * (φ i * φ j) else 0) ≤ (T1 i j + T1 j i) / 2 := by
    intro i hi j hj
    by_cases hij : F.Adj i j
    · have hji : F.Adj j i := hij.symm
      simp only [T1, if_pos hij, if_pos hji]
      obtain ⟨hl0, _, hll⟩ := h.hℓ i hi j hj hij
      have hui := h.hu0 i hi
      have huj := h.hu0 j hj
      have hc : 0 < u i * ℓ i j / u j := div_pos (mul_pos hui hl0) huj
      have hcc : (u i * ℓ i j / u j) * (u j * ℓ j i / u i) = 1 := by
        have e : (u i * ℓ i j / u j) * (u j * ℓ j i / u i) = ℓ i j * ℓ j i := by
          field_simp
        rw [e, hll]
      have hAM := two_mul_le_recip (a := z i) (b := z j) hc hcc
      have hP : 0 ≤ φ i * φ j := mul_nonneg (hφ0 i hi) (hφ0 j hj)
      have := mul_le_mul_of_nonneg_right hAM hP
      nlinarith
    · have hji : ¬ F.Adj j i := fun hh => hij hh.symm
      simp only [T1, if_neg hij, if_neg hji]
      norm_num
  -- (b) the symmetrised double sum
  have hb : ∑ i ∈ X, ∑ j ∈ X, (T1 i j + T1 j i) / 2 = ∑ i ∈ X, ∑ j ∈ X, T1 i j := by
    have e1 : ∑ i ∈ X, ∑ j ∈ X, (T1 i j + T1 j i) / 2 =
        (∑ i ∈ X, ∑ j ∈ X, T1 i j + ∑ i ∈ X, ∑ j ∈ X, T1 j i) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
    have e2 : ∑ i ∈ X, ∑ j ∈ X, T1 j i = ∑ i ∈ X, ∑ j ∈ X, T1 i j := Finset.sum_comm
    rw [e1, e2]
    ring
  -- (c) one edge term
  have hc : ∀ i ∈ X, ∀ j ∈ X, T1 i j ≤
      z i * z i * u i * φ i * (if F.Adj i j then ℓ i j / ((Δ : ℝ) * b j) else 0) +
        W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * φ i * β j := by
    intro i hi j hj
    have hnn : 0 ≤ W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * φ i * β j :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h.hK) ht) (hφ0 i hi)) (hβ0 j)
    by_cases hij : F.Adj i j
    · simp only [T1, if_pos hij]
      obtain ⟨hl0, hlK, _⟩ := h.hℓ i hi j hj hij
      have hmain := edge_term_le (zi := z i) (ui := u i) (uj := u j) (l := ℓ i j) (φi := φ i)
        (φj := φ j) (g := 1 / ((Δ : ℝ) * b j)) (β := β j) (t := 2 / (s * (Δ : ℝ)))
        (W2 := W₀ ^ 2) (K := K) (h.zz_le hi) (h.hu0 i hi) (h.u_le_one i hi) (h.hu0 j hj)
        hl0 hlK (hφ0 i hi) (h.phi_le_bad hσ hj c) (hβ0 j) ht
      rw [mul_one_div] at hmain
      exact hmain
    · simp only [T1, if_neg hij, mul_zero, zero_add]
      exact hnn
  -- (d) sum over `j`
  have hd : ∀ i ∈ X, ∑ j ∈ X, T1 i j ≤
      z i * z i * u i * y i * φ i + W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * φ i * ∑ j ∈ X, β j := by
    intro i hi
    calc ∑ j ∈ X, T1 i j ≤ ∑ j ∈ X,
          (z i * z i * u i * φ i * (if F.Adj i j then ℓ i j / ((Δ : ℝ) * b j) else 0) +
            W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * φ i * β j) :=
          Finset.sum_le_sum fun j hj => hc i hi j hj
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h.hydef i hi]
          ring
  -- (e) sum over `i`
  have hβsum : 0 ≤ ∑ j ∈ X, β j := Finset.sum_nonneg fun j _ => hβ0 j
  have hφsum : ∑ i ∈ X, φ i ≤ 2 / s := h.sum_phi_le hσ c
  calc ∑ i ∈ X, ∑ j ∈ X,
        (if F.Adj i j then z i * z j * (tPhi F L u i σ c * tPhi F L u j σ c) else 0)
      ≤ ∑ i ∈ X, ∑ j ∈ X, (T1 i j + T1 j i) / 2 :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ha i hi j hj
    _ = ∑ i ∈ X, ∑ j ∈ X, T1 i j := hb
    _ ≤ ∑ i ∈ X, (z i * z i * u i * y i * φ i +
          W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * φ i * ∑ j ∈ X, β j) :=
        Finset.sum_le_sum hd
    _ = ∑ i ∈ X, z i * z i * u i * y i * φ i +
          W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * (∑ i ∈ X, φ i) * ∑ j ∈ X, β j := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ∑ i ∈ X, z i * z i * u i * y i * φ i +
          W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * (2 / s) * ∑ j ∈ X, β j := by
        have h1 : W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * (∑ i ∈ X, φ i) ≤
            W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * (2 / s) :=
          mul_le_mul_of_nonneg_left hφsum (mul_nonneg (mul_nonneg (sq_nonneg _) h.hK) ht)
        have h2 := mul_le_mul_of_nonneg_right h1 hβsum
        linarith
    _ = _ := by
        have e : W₀ ^ 2 * K * (2 / (s * (Δ : ℝ))) * (2 / s) =
            W₀ ^ 2 * K * (4 / (s ^ 2 * (Δ : ℝ))) := by
          have := h.Δpos.ne'
          have := h.hs.ne'
          field_simp
          ring
        rw [e]

/-- **Variance estimate** (Step 2, second half). -/
lemma varT_bound :
    pairE (Ω F L) Γ (tM X f u) (fun σ c => tYt F L X u z σ c ^ 2) ≤
      ∑ i ∈ X, z i * w i * pairE (Ω F L) Γ (tM X f u) (tInd i) +
        W₀ ^ 2 * (4 / (s ^ 2 * (Δ : ℝ))) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) +
        W₀ ^ 2 * (1 / ε + 2 / s + Y₀) * cenErr F L X f α +
        W₀ ^ 2 * K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) *
          pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  classical
  set S := pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) with hS_def
  have hSpos : 0 < S := h.S_pos
  let Vf : V → (V → C) → C → ℝ := fun i σ c =>
    z i * ∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)
  let Ef : (V → C) → C → ℝ := fun σ c =>
    ∑ i ∈ X, ∑ j ∈ X,
      (if F.Adj i j then z i * z j * (tPhi F L u i σ c * tPhi F L u j σ c) else 0)
  -- pointwise decomposition of `Ỹ²`
  have hdecomp : ∀ σ ∈ Ω F L, ∀ c ∈ Γ σ, tYt F L X u z σ c ^ 2 =
      ∑ i ∈ X, (z i * z i * (tTheta F L u i σ c * tTheta F L u i σ c) +
        tTheta F L u i σ c * Vf i σ c) + Ef σ c := by
    intro σ hσ c _
    have h1 : tYt F L X u z σ c ^ 2 =
        ∑ i ∈ X, z i * tTheta F L u i σ c * tYt F L X u z σ c := by
      rw [sq, ← Finset.sum_mul]
      rfl
    rw [h1]
    show _ = _ + ∑ i ∈ X, ∑ j ∈ X,
      (if F.Adj i j then z i * z j * (tPhi F L u i σ c * tPhi F L u j σ c) else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hY : tYt F L X u z σ c = z i * tTheta F L u i σ c +
        ∑ j ∈ X.erase i, z j * tTheta F L u j σ c := by
      unfold tYt
      exact (Finset.add_sum_erase X (fun j => z j * tTheta F L u j σ c) hi).symm
    have hsplit : ∑ j ∈ X.erase i, z j * tTheta F L u j σ c =
        ∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c) +
          ∑ j ∈ X, (if F.Adj i j then z j * tTheta F L u j σ c else 0) := by
      have e1 : ∑ j ∈ X, (if F.Adj i j then z j * tTheta F L u j σ c else 0) =
          ∑ j ∈ X.erase i, (if F.Adj i j then z j * tTheta F L u j σ c else 0) := by
        refine (Finset.sum_erase X ?_).symm
        rw [if_neg (F.irrefl)]
      rw [e1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hedge : z i * tTheta F L u i σ c *
          ∑ j ∈ X, (if F.Adj i j then z j * tTheta F L u j σ c else 0) =
        ∑ j ∈ X,
          (if F.Adj i j then z i * z j * (tPhi F L u i σ c * tPhi F L u j σ c) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : F.Adj i j
      · rw [if_pos hij, if_pos hij, ← tTheta_mul_adj u hσ hij c]
        ring
      · rw [if_neg hij, if_neg hij, mul_zero]
    rw [hY, hsplit, ← hedge]
    show _ = z i * z i * (tTheta F L u i σ c * tTheta F L u i σ c) +
      tTheta F L u i σ c *
        (z i * ∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)) + _
    ring
  have hsplit : pairE (Ω F L) Γ (tM X f u) (fun σ c => tYt F L X u z σ c ^ 2) =
      ∑ i ∈ X, z i * z i *
          pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * tTheta F L u i σ c) +
        ∑ i ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * Vf i σ c) +
        pairE (Ω F L) Γ (tM X f u) Ef := by
    rw [pairE_congr _ _ _ hdecomp, pairE_add, pairE_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairE_add, pairE_smul]
  -- diagonal terms
  set t : ℝ := 2 / (s * (Δ : ℝ)) with ht_def
  have ht0 : 0 ≤ t := div_nonneg zero_le_two h.sΔpos.le
  have hdiag_i : ∀ i ∈ X,
      pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * tTheta F L u i σ c) ≤
        pairE (Ω F L) Γ (tM X f u) (tInd i) + t ^ 2 * S := by
    intro i hi
    have h1 : pairE (Ω F L) Γ (tM X f u) (fun σ c => tInd i σ c + t ^ 2 * 1) =
        pairE (Ω F L) Γ (tM X f u) (tInd i) + t ^ 2 * S := by
      rw [pairE_add, pairE_smul]
    rw [← h1]
    refine pairE_mono _ _ h.m_nonneg fun σ hσ c _ => ?_
    unfold tTheta
    have hI := tInd_sq i σ c
    have hI0 := tInd_nonneg i σ c
    have hφ0 := h.phi_nonneg hσ hi c
    have hφ1 : tPhi F L u i σ c ≤ t := h.phi_le hσ hi c
    have hφsq : tPhi F L u i σ c * tPhi F L u i σ c ≤ t ^ 2 := by
      rw [sq]; exact mul_le_mul hφ1 hφ1 hφ0 ht0
    nlinarith [mul_nonneg hI0 hφ0]
  have hdiag : ∑ i ∈ X, z i * z i *
        pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * tTheta F L u i σ c) ≤
      ∑ i ∈ X, z i * z i * pairE (Ω F L) Γ (tM X f u) (tInd i) +
        W₀ ^ 2 * (4 / (s ^ 2 * (Δ : ℝ))) * S := by
    have h1 : ∀ i ∈ X, z i * z i *
          pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * tTheta F L u i σ c) ≤
        z i * z i * pairE (Ω F L) Γ (tM X f u) (tInd i) + W₀ ^ 2 * (t ^ 2 * S) := by
      intro i hi
      have h2 := mul_le_mul_of_nonneg_left (hdiag_i i hi) (mul_self_nonneg (z i))
      have h3 : z i * z i * (t ^ 2 * S) ≤ W₀ ^ 2 * (t ^ 2 * S) :=
        mul_le_mul_of_nonneg_right (h.zz_le hi) (mul_nonneg (sq_nonneg _) hSpos.le)
      linarith
    calc _ ≤ ∑ i ∈ X, (z i * z i * pairE (Ω F L) Γ (tM X f u) (tInd i) +
          W₀ ^ 2 * (t ^ 2 * S)) := Finset.sum_le_sum h1
      _ = ∑ i ∈ X, z i * z i * pairE (Ω F L) Γ (tM X f u) (tInd i) +
          (X.card : ℝ) * (W₀ ^ 2 * (t ^ 2 * S)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ X, z i * z i * pairE (Ω F L) Γ (tM X f u) (tInd i) +
          (Δ : ℝ) * (W₀ ^ 2 * (t ^ 2 * S)) := by
          have := mul_le_mul_of_nonneg_right h.kΔ
            (mul_nonneg (sq_nonneg W₀) (mul_nonneg (sq_nonneg t) hSpos.le))
          linarith
      _ = _ := by
          have e : (Δ : ℝ) * (W₀ ^ 2 * (t ^ 2 * S)) = W₀ ^ 2 * (4 / (s ^ 2 * (Δ : ℝ))) * S := by
            rw [ht_def]
            have := h.Δpos.ne'
            have := h.hs.ne'
            field_simp
            ring
          rw [e]
  -- nonadjacent terms
  have hK0 : 0 ≤ W₀ ^ 2 * (1 / ε + 2 / s) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (one_div_pos.mpr h.hε).le (div_pos two_pos h.hs).le)
  have hcenN := center_sum F L X Γ f u h.hΓinv h.u_nonneg h.u_le_one
    (fun σ hσ i hi => h.av2 hσ hi) Vf
    (by
      intro i hi σ hσ b' hb' c
      show z i * ∑ j ∈ X.erase i,
          (if F.Adj i j then 0 else z j * tTheta F L u j (recolor σ i b') c) =
        z i * ∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hij : F.Adj i j
      · rw [if_pos hij, if_pos hij]
      · rw [if_neg hij, if_neg hij]
        unfold tTheta
        rw [tInd_recolor_ne (Finset.ne_of_mem_erase hj), tPhi_recolor_nonadj F L u hij])
    hK0
    (by
      intro i hi σ hσ c hc
      have hsub : ∀ j ∈ X.erase i, j ∈ X := fun j hj => Finset.mem_of_mem_erase hj
      have hW0 : 0 ≤ tW (X.erase i) u σ c :=
        tW_nonneg (fun j hj => h.u_nonneg j (hsub j hj)) σ c
      have hW1 : tW (X.erase i) u σ c ≤ 1 :=
        tW_le_one (fun j hj => h.u_nonneg j (hsub j hj))
          (fun j hj => h.u_le_one j (hsub j hj)) σ c
      have hn := tW_mul_sum_tInd_le (Y' := X.erase i) (u := u) h.hε h.hε1
        (fun j hj => h.u_nonneg j (hsub j hj)) (fun j hj => h.hu1 j (hsub j hj)) σ c
      have hn0 : 0 ≤ ∑ j ∈ X.erase i, tInd j σ c :=
        Finset.sum_nonneg fun j _ => tInd_nonneg j σ c
      have hφs : ∑ j ∈ X.erase i, tPhi F L u j σ c ≤ 2 / s :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i X)
          (fun j hj _ => h.phi_nonneg hσ hj c)).trans (h.sum_phi_le hσ c)
      have hφs0 : 0 ≤ ∑ j ∈ X.erase i, tPhi F L u j σ c :=
        Finset.sum_nonneg fun j hj => h.phi_nonneg hσ (hsub j hj) c
      have habs : |∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)| ≤
          W₀ * (∑ j ∈ X.erase i, tInd j σ c + ∑ j ∈ X.erase i, tPhi F L u j σ c) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hφ0 := h.phi_nonneg hσ (hsub j hj) c
        have hI0 := tInd_nonneg j σ c
        have hzW := h.z_le_W (hsub j hj)
        have hz0 := (h.hz0 j (hsub j hj)).le
        have hnn : 0 ≤ W₀ * (tInd j σ c + tPhi F L u j σ c) :=
          mul_nonneg h.hW₀ (add_nonneg hI0 hφ0)
        split_ifs
        · rw [abs_zero]; exact hnn
        · rw [abs_mul, abs_of_nonneg hz0]
          have hth : |tTheta F L u j σ c| ≤ tInd j σ c + tPhi F L u j σ c := by
            unfold tTheta
            rw [abs_le]
            constructor <;> linarith
          exact mul_le_mul hzW hth (abs_nonneg _) h.hW₀
      show |z i * (∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)) *
        tW (X.erase i) u σ c| ≤ _
      rw [abs_mul, abs_mul, abs_of_nonneg (h.hz0 i hi).le, abs_of_nonneg hW0]
      have hinner : |∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)| *
          tW (X.erase i) u σ c ≤ W₀ * (1 / ε + 2 / s) := by
        calc _ ≤ W₀ * (∑ j ∈ X.erase i, tInd j σ c + ∑ j ∈ X.erase i, tPhi F L u j σ c) *
              tW (X.erase i) u σ c := mul_le_mul_of_nonneg_right habs hW0
          _ = W₀ * (tW (X.erase i) u σ c * ∑ j ∈ X.erase i, tInd j σ c +
              (∑ j ∈ X.erase i, tPhi F L u j σ c) * tW (X.erase i) u σ c) := by ring
          _ ≤ W₀ * (1 / ε + 2 / s) := by
              refine mul_le_mul_of_nonneg_left (add_le_add hn ?_) h.hW₀
              exact (mul_le_of_le_one_right hφs0 hW1).trans hφs
      have hinner0 : 0 ≤
          |∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)| *
            tW (X.erase i) u σ c := mul_nonneg (abs_nonneg _) hW0
      calc z i * |∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)| *
            tW (X.erase i) u σ c
          = z i * (|∑ j ∈ X.erase i, (if F.Adj i j then 0 else z j * tTheta F L u j σ c)| *
            tW (X.erase i) u σ c) := by ring
        _ ≤ W₀ * (W₀ * (1 / ε + 2 / s)) := mul_le_mul (h.z_le_W hi) hinner hinner0 h.hW₀
        _ = W₀ ^ 2 * (1 / ε + 2 / s) := by ring)
    h.hα
  -- edge terms
  have hedge : pairE (Ω F L) Γ (tM X f u) Ef ≤
      ∑ i ∈ X, z i * z i * u i * y i *
          pairE (Ω F L) Γ (tM X f u) (fun σ c => tPhi F L u i σ c) +
        W₀ ^ 2 * K * (4 / (s ^ 2 * (Δ : ℝ))) *
          ∑ j ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ _ => badI F L Δ b j σ) := by
    have h1 : pairE (Ω F L) Γ (tM X f u) (fun σ c =>
          ∑ i ∈ X, z i * z i * u i * y i * tPhi F L u i σ c +
            W₀ ^ 2 * K * (4 / (s ^ 2 * (Δ : ℝ))) * ∑ j ∈ X, badI F L Δ b j σ) =
        ∑ i ∈ X, z i * z i * u i * y i *
            pairE (Ω F L) Γ (tM X f u) (fun σ c => tPhi F L u i σ c) +
          W₀ ^ 2 * K * (4 / (s ^ 2 * (Δ : ℝ))) *
            ∑ j ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ _ => badI F L Δ b j σ) := by
      rw [pairE_add, pairE_sum, pairE_smul, pairE_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => pairE_smul _ _ _ _ _
    rw [← h1]
    exact pairE_mono _ _ h.m_nonneg fun σ hσ c _ => h.edge_pointwise hσ c
  -- replacing `φ_i` by `1_i`
  have hK0' : 0 ≤ W₀ ^ 2 * Y₀ := mul_nonneg (sq_nonneg _) h.hY₀
  have hcenC := center_sum F L X Γ f u h.hΓinv h.u_nonneg h.u_le_one
    (fun σ hσ i hi => h.av2 hσ hi) (fun i _ _ => z i * z i * u i * y i)
    (fun i _ σ _ b' _ c => rfl) hK0'
    (by
      intro i hi σ hσ c hc
      have hsub : ∀ j ∈ X.erase i, j ∈ X := fun j hj => Finset.mem_of_mem_erase hj
      have hW0 : 0 ≤ tW (X.erase i) u σ c :=
        tW_nonneg (fun j hj => h.u_nonneg j (hsub j hj)) σ c
      have hW1 : tW (X.erase i) u σ c ≤ 1 :=
        tW_le_one (fun j hj => h.u_nonneg j (hsub j hj))
          (fun j hj => h.u_le_one j (hsub j hj)) σ c
      have hc0 : 0 ≤ z i * z i * u i * y i :=
        mul_nonneg (mul_nonneg (mul_self_nonneg _) (h.u_nonneg i hi)) (h.hy0 i hi)
      rw [abs_of_nonneg (mul_nonneg hc0 hW0)]
      have h1 : z i * z i * u i ≤ W₀ ^ 2 * 1 :=
        mul_le_mul (h.zz_le hi) (h.u_le_one i hi) (h.u_nonneg i hi) (sq_nonneg _)
      have h2 : z i * z i * u i * y i ≤ W₀ ^ 2 * 1 * Y₀ :=
        mul_le_mul h1 (h.hyY i hi) (h.hy0 i hi) (by positivity)
      calc z i * z i * u i * y i * tW (X.erase i) u σ c ≤ z i * z i * u i * y i :=
            mul_le_of_le_one_right hc0 hW1
        _ ≤ W₀ ^ 2 * Y₀ := by linarith)
    h.hα
  have hphi : ∑ i ∈ X, z i * z i * u i * y i *
        pairE (Ω F L) Γ (tM X f u) (fun σ c => tPhi F L u i σ c) =
      ∑ i ∈ X, z i * z i * u i * y i * pairE (Ω F L) Γ (tM X f u) (tInd i) -
        ∑ i ∈ X, pairE (Ω F L) Γ (tM X f u)
          (fun σ c => tTheta F L u i σ c * (z i * z i * u i * y i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : pairE (Ω F L) Γ (tM X f u)
          (fun σ c => tTheta F L u i σ c * (z i * z i * u i * y i)) =
        z i * z i * u i * y i * (pairE (Ω F L) Γ (tM X f u) (tInd i) -
          pairE (Ω F L) Γ (tM X f u) (fun σ c => tPhi F L u i σ c)) := by
      rw [← pairE_sub, ← pairE_smul]
      refine pairE_congr _ _ _ fun σ _ c _ => ?_
      unfold tTheta
      ring
    rw [e]
    ring
  -- bad events
  have hbad : W₀ ^ 2 * K * (4 / (s ^ 2 * (Δ : ℝ))) *
        ∑ j ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ _ => badI F L Δ b j σ) ≤
      W₀ ^ 2 * K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * S := by
    have h1 := h.sum_bad_le
    have hcoef : 0 ≤ W₀ ^ 2 * K * (4 / (s ^ 2 * (Δ : ℝ))) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) h.hK)
        (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) h.Δpos.le))
    have h2 := mul_le_mul_of_nonneg_left h1 hcoef
    have e : W₀ ^ 2 * K * (4 / (s ^ 2 * (Δ : ℝ))) *
          ((Δ : ℝ) * (C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * (1 + 1 / s)) * S) =
        W₀ ^ 2 * K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * S := by
      have := h.Δpos.ne'
      have := h.hs.ne'
      field_simp
    rw [← e]
    exact h2
  -- assembly
  have hzw : ∑ i ∈ X, z i * w i * pairE (Ω F L) Γ (tM X f u) (tInd i) =
      ∑ i ∈ X, z i * z i * pairE (Ω F L) Γ (tM X f u) (tInd i) +
        ∑ i ∈ X, z i * z i * u i * y i * pairE (Ω F L) Γ (tM X f u) (tInd i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← h.hz i hi]
    ring
  have hcenN' := (abs_le.mp hcenN).2
  have hcenC' := (abs_le.mp hcenC).1
  rw [hsplit, hzw]
  have e : W₀ ^ 2 * (1 / ε + 2 / s + Y₀) * cenErr F L X f α =
      W₀ ^ 2 * (1 / ε + 2 / s) * cenErr F L X f α + W₀ ^ 2 * Y₀ * cenErr F L X f α := by ring
  rw [e]
  linarith

/-- The centring error in terms of `S`. -/
lemma cen_le :
    cenErr F L X f α ≤
      (2 / s) * (ϰ / α + 2 * α) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
  unfold cenErr
  have hZ := h.hZ
  have hα := h.hα
  have h1 : (∑ i ∈ X, finNormSq (Ω F L) (Qv F L i f)) / α ≤
      ϰ * (Δ : ℝ) * finNormSq (Ω F L) f / α :=
    div_le_div_of_nonneg_right h.hD hα.le
  have h2 : 2 * α * (X.card : ℝ) * finNormSq (Ω F L) f ≤
      2 * α * (Δ : ℝ) * finNormSq (Ω F L) f := by
    have := mul_le_mul_of_nonneg_left h.kΔ (by linarith : (0 : ℝ) ≤ 2 * α)
    exact mul_le_mul_of_nonneg_right this hZ.le
  have h3 : (Δ : ℝ) * finNormSq (Ω F L) f ≤
      (1 / s) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by
    have h4 := mul_le_mul_of_nonneg_left h.hS (one_div_pos.mpr h.hs).le
    have h5 : 1 / s * (s * (Δ : ℝ) * finNormSq (Ω F L) f) = (Δ : ℝ) * finNormSq (Ω F L) f := by
      have := h.hs.ne'
      field_simp
    linarith
  have hc : 0 ≤ ϰ / α + 2 * α := add_nonneg (div_nonneg h.hϰ hα.le) (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hc)
  have e1 : 2 * (ϰ * (Δ : ℝ) * finNormSq (Ω F L) f / α +
      2 * α * (Δ : ℝ) * finNormSq (Ω F L) f) =
      2 * (ϰ / α + 2 * α) * ((Δ : ℝ) * finNormSq (Ω F L) f) := by
    field_simp
  have e2 : 2 * (ϰ / α + 2 * α) * (1 / s * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1)) =
      2 / s * (ϰ / α + 2 * α) * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) := by ring
  linarith

/-- **Near convexity at a fixed tilt** (Step 3):
`⟪Y²⟫ S - ⟪Y⟫² ≥ (∑_i z_i w_i ⟪1_i⟫) S - η S²`. -/
theorem near_convex :
    (∑ i ∈ X, z i * w i * pairE (Ω F L) Γ (tM X f u) (tInd i)) *
        pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) -
      etaErr s ε W₀ Y₀ K C₀ ϰ α Δ * pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) ^ 2 ≤
    pairE (Ω F L) Γ (tM X f u) (fun σ c => tY X w σ c ^ 2) *
        pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) -
      pairE (Ω F L) Γ (tM X f u) (tY X w) ^ 2 := by
  set S := pairE (Ω F L) Γ (tM X f u) (fun _ _ => 1) with hS_def
  have hSpos : 0 < S := h.S_pos
  set EY := pairE (Ω F L) Γ (tM X f u) (tY X w) with hEY
  set Sw := ∑ i ∈ X, z i * w i * pairE (Ω F L) Γ (tM X f u) (tInd i) with hSw
  set μ : ℝ := EY / S with hμ
  have hμ0 : 0 ≤ μ := div_nonneg h.pairE_tY_nonneg hSpos.le
  have hμle : μ ≤ W₀ / s := by
    rw [hμ, div_le_iff₀ hSpos]
    exact h.pairE_tY_le
  have hcov := h.cov_bound hμ0 hμle
  have hvar := h.varT_bound
  have hcen := h.cen_le
  rw [← hS_def] at hcov hvar hcen
  rw [← hSw] at hcov hvar
  -- the nonnegative square
  have hsq : 0 ≤ pairE (Ω F L) Γ (tM X f u)
      (fun σ c => (tY X w σ c - μ - tYt F L X u z σ c) ^ 2) :=
    pairE_nonneg _ _ h.m_nonneg fun σ _ c _ => sq_nonneg _
  have hexp : pairE (Ω F L) Γ (tM X f u)
        (fun σ c => (tY X w σ c - μ - tYt F L X u z σ c) ^ 2) =
      pairE (Ω F L) Γ (tM X f u) (fun σ c => tY X w σ c ^ 2) - 2 * μ * EY + μ ^ 2 * S -
        2 * pairE (Ω F L) Γ (tM X f u) (fun σ c => (tY X w σ c - μ) * tYt F L X u z σ c) +
        pairE (Ω F L) Γ (tM X f u) (fun σ c => tYt F L X u z σ c ^ 2) := by
    have e1 : ∀ σ ∈ Ω F L, ∀ c ∈ Γ σ, (tY X w σ c - μ - tYt F L X u z σ c) ^ 2 =
        tY X w σ c ^ 2 + (-(2 * μ) * tY X w σ c + (μ ^ 2 * 1 +
          (-2 * ((tY X w σ c - μ) * tYt F L X u z σ c) + tYt F L X u z σ c ^ 2))) := by
      intro σ _ c _
      ring
    rw [pairE_congr _ _ _ e1, pairE_add, pairE_add, pairE_add, pairE_add, pairE_smul,
      pairE_smul, pairE_smul]
    ring
  rw [hexp] at hsq
  have hμS : μ * S = EY := by rw [hμ]; field_simp
  have hmu2 : -(2 * μ * EY) + μ ^ 2 * S = -(EY ^ 2 / S) := by
    rw [hμ]; field_simp; ring
  -- `⟪Y²⟫ - EY²/S ≥ 2 Cov - VarT`
  have hmain : Sw - (2 * (W₀ ^ 2 * (2 / (s ^ 2 * (Δ : ℝ))) * S +
        W₀ ^ 2 * (1 / ε + 1 / s) * cenErr F L X f α) +
      (W₀ ^ 2 * (4 / (s ^ 2 * (Δ : ℝ))) * S +
        W₀ ^ 2 * (1 / ε + 2 / s + Y₀) * cenErr F L X f α +
        W₀ ^ 2 * K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * S)) ≤
      pairE (Ω F L) Γ (tM X f u) (fun σ c => tY X w σ c ^ 2) - EY ^ 2 / S := by
    linarith
  have hcenW : W₀ ^ 2 * (3 / ε + 4 / s + Y₀) * cenErr F L X f α ≤
      W₀ ^ 2 * (3 / ε + 4 / s + Y₀) * ((2 / s) * (ϰ / α + 2 * α) * S) :=
    mul_le_mul_of_nonneg_left hcen
      (mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (div_pos (by norm_num) h.hε).le
        (div_pos (by norm_num) h.hs).le) h.hY₀))
  have hη : Sw - etaErr s ε W₀ Y₀ K C₀ ϰ α Δ * S ≤
      pairE (Ω F L) Γ (tM X f u) (fun σ c => tY X w σ c ^ 2) - EY ^ 2 / S := by
    unfold etaErr
    have e : 2 * (W₀ ^ 2 * (2 / (s ^ 2 * (Δ : ℝ))) * S +
        W₀ ^ 2 * (1 / ε + 1 / s) * cenErr F L X f α) +
      (W₀ ^ 2 * (4 / (s ^ 2 * (Δ : ℝ))) * S +
        W₀ ^ 2 * (1 / ε + 2 / s + Y₀) * cenErr F L X f α +
        W₀ ^ 2 * K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * S) =
      W₀ ^ 2 * (8 / (s ^ 2 * (Δ : ℝ))) * S +
        W₀ ^ 2 * K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * S +
        W₀ ^ 2 * (3 / ε + 4 / s + Y₀) * cenErr F L X f α := by ring
    rw [e] at hmain
    have e2 : W₀ ^ 2 * (8 / (s ^ 2 * (Δ : ℝ)) +
          K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) +
          (3 / ε + 4 / s + Y₀) * (2 / s * (ϰ / α + 2 * α))) * S =
        W₀ ^ 2 * (8 / (s ^ 2 * (Δ : ℝ))) * S +
        W₀ ^ 2 * K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ + 1 / (Δ : ℝ) ^ 2) * S +
        W₀ ^ 2 * (3 / ε + 4 / s + Y₀) * ((2 / s) * (ϰ / α + 2 * α) * S) := by ring
    rw [e2]
    linarith
  have hfin := mul_le_mul_of_nonneg_right hη hSpos.le
  have e3 : (pairE (Ω F L) Γ (tM X f u) (fun σ c => tY X w σ c ^ 2) - EY ^ 2 / S) * S =
      pairE (Ω F L) Γ (tM X f u) (fun σ c => tY X w σ c ^ 2) * S - EY ^ 2 := by
    field_simp
  rw [e3] at hfin
  linarith

end TiltHyp

end Var

end ColoringTriangleFree
