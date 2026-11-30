import ColoringFiveQuarters.GhostLift

/-!
# Capped ghost-colour lift with general caps: definitions and basic properties

Generalisation of Section 4.2 of the 5/4 paper (`ColoringFiveQuarters.GhostLift`).
There the activity caps are the specific `Λcap F Δ v ∈ [γ₀/Δ, 5/Δ)`, the lists satisfy
`|L_v| ≥ 5Δ/4`, and the hard-core gap is the specific `thetaParam C_hc`.  Here:

* the caps are an arbitrary function `Λ : V → ℝ` with `c₋/Δ ≤ Λ_v ≤ c₊/Δ`;
* the lists have surplus `sΔ`: `|L_v| ≥ deg_F(v) + sΔ`;
* the hard-core gap `θ` is the *hypothesis* (HC) of Theorem C (`HCGap`).

All hypotheses are bundled in `LiftHyp`.  Definitions and lemmas of the 5/4 development that do
not mention the caps (`Kc`, `Uc`, `restoreColor`, `replaceSet`, ...) are reused unchanged.
The proofs below are the proofs of the 5/4 development with the constants made symbolic.
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace ColoringTriangleFree

section LiftDefs

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Hypothesis (HC) of Theorem C: every hard-core measure on an induced subgraph `F[U]` with
activities `0 < λ_v ≤ Λ_v` has unit-rate heat-bath Poincaré constant at least `θ`. -/
def HCGap (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ) (θ : ℝ) : Prop :=
  ∀ (U : Finset V) (lam : {u // u ∈ U} → ℝ), (∀ u, 0 < lam u ∧ lam u ≤ Λ u.1) →
    ∀ g : Finset {u // u ∈ U} → ℝ,
      θ * hcVar (F.induce (U : Set V)) lam g ≤ hcDirichlet (F.induce (U : Set V)) lam g

/-- Standing hypotheses of Lemma C2 (capped lift): maximum degree at most `Δ`, list surplus
`sΔ ≥ 4`, caps in `[c₋/Δ, c₊/Δ]`, and the hard-core gap hypothesis (HC) with `θ ∈ (0, 1]`. -/
structure LiftHyp (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (L : V → Finset C)
    (Λ : V → ℝ) (s cm cp θ : ℝ) : Prop where
  hdeg : ∀ v, F.degree v ≤ Δ
  hs : 0 < s
  hsΔ : 4 ≤ s * (Δ : ℝ)
  hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ)
  hcm : 0 < cm
  hcmcp : cm ≤ cp
  hΛlo : ∀ v, cm / (Δ : ℝ) ≤ Λ v
  hΛhi : ∀ v, Λ v ≤ cp / (Δ : ℝ)
  hθ : 0 < θ
  hθ1 : θ ≤ 1
  hHC : HCGap F Λ θ

/-- Erasure probability `α_v(σ) = min(1, (a_v(σ) - 1) Λ_v)`. -/
noncomputable def alphaProb (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (σ : V → C) (v : V) : ℝ :=
  min 1 (((availCard F L σ v : ℝ) - 1) * Λ v)

/-- Capped hard-core activity `λ̃_v(σ) = min((a_v(σ) - 1)⁻¹, Λ_v)`. -/
noncomputable def lamTilde (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (σ : V → C) (v : V) : ℝ :=
  min (1 / ((availCard F L σ v : ℝ) - 1)) (Λ v)

/-- Capped birth probability `b̃_v(σ) = λ̃_v(σ) / (1 + λ̃_v(σ))`. -/
noncomputable def birthTilde (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (σ : V → C) (v : V) : ℝ :=
  lamTilde F Λ L σ v / (1 + lamTilde F Λ L σ v)

/-- Fiber activity function on `Uc F L c η`. -/
noncomputable def fiberLam (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (η : V → C) (u : {v // v ∈ Uc F L c η}) : ℝ :=
  lamTilde F Λ L η u.1

/-- Product of `1 - α_i(η)` over `i ∈ K_c(η)`. -/
noncomputable def kcFactor (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (η : V → C) : ℝ :=
  ∏ i ∈ Kc c η, (1 - alphaProb F Λ L η i)

/-- Hard-core partition function `Z(η)` on `F[U_c(η)]`. -/
noncomputable def fiberZ (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (η : V → C) : ℝ :=
  hcZ (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)

/-- Unnormalized joint weight `|Ω| * μ̂_c(η, I)`. -/
noncomputable def jointWeight (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (η : V → C) (I : Finset {v // v ∈ Uc F L c η}) : ℝ :=
  kcFactor F Λ L c η * hcWeight (fiberLam F Λ L c η) I

/-- Unnormalized background marginal `|Ω| * ϖ_c(η) = kcFactor(η) * Z(η)`. -/
noncomputable def bgWeight (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (η : V → C) : ℝ :=
  kcFactor F Λ L c η * fiberZ F Λ L c η

/-- Fiber conditional mean `m_η = ν_η(g_η)`. -/
noncomputable def fiberMean (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (f : (V → C) → ℝ) (η : V → C) : ℝ :=
  hcE (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η)
    (fun I => f (restoreColor c η (liftSet I)))

/-- Partial forward conditional weight on a subset `S ⊆ K_c(σ)` for erased set `J ⊆ S`. -/
noncomputable def fwdProbOn (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (σ : V → C) (S J : Finset V) : ℝ :=
  (∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) * (∏ k ∈ J, lamTilde F Λ L σ k)

/-- Forward conditional probability of `(J, η)` given `σ`. -/
noncomputable def fwdProb (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (σ : V → C) (J : Finset V) : ℝ :=
  fwdProbOn F Λ L σ (Kc c σ) J

/-- Exact-mean capped ghost-color lift `f_c(σ) = E_{μ̂_c}[m_η | π_η(I) = σ]`. -/
noncomputable def liftFc (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (f : (V → C) → ℝ) (c : C) (σ : V → C) : ℝ :=
  ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
    fwdProb F Λ L c σ J * fiberMean F Λ L c f η

end LiftDefs

section LiftProperties

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {Λ : V → ℝ} {s cm cp θ : ℝ}

/-- Degree in an induced subgraph is at most the degree in the ambient graph
(copy of a private lemma of the 5/4 development). -/
lemma degree_induce_le (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V)
    (u : {v // v ∈ S}) :
    (F.induce (S : Set V)).degree u ≤ F.degree u.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub :
      ((F.induce (S : Set V)).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        F.neighborFinset u.1 := by
    intro w hw
    rw [Finset.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  calc
    ((F.induce (S : Set V)).neighborFinset u).card
        = (((F.induce (S : Set V)).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
          (Finset.card_map _).symm
    _ ≤ (F.neighborFinset u.1).card := Finset.card_le_card hsub

/-! #### Constants of Lemma C2 as explicit functions of `(s, c₋, c₊)` -/

/-- `K₁(s, c₋) = 2 + 4/(s c₋)` (replaces the constant `4` of the 5/4 development). -/
noncomputable def liftK1 (s cm : ℝ) : ℝ := 2 + 4 / (s * cm)

/-- `K₃(s, c₊) = 16 c₊ / s` (replaces the constant `55` of the 5/4 development). -/
noncomputable def liftK3 (s cp : ℝ) : ℝ := 16 * cp / s

/-- Bad-vertex constant `C_bad(s, c₋, c₊) = 2 (K₁ + K₃)` (replaces `120`). -/
noncomputable def liftCbad (s cm cp : ℝ) : ℝ := 2 * (liftK1 s cm + liftK3 s cp)

/-- Variance-sensitivity constant `C₂(s, c₊) = 4 c₊ exp(6/s) / s³` (replaces `2·10⁸`). -/
noncomputable def liftC2 (s cp : ℝ) : ℝ := 4 * cp * Real.exp (6 / s) / s ^ 3

/-- Diagonal variance-sensitivity constant `1/s` (replaces `4` of the 5/4 development). -/
noncomputable def liftKd (s : ℝ) : ℝ := 1 / s

/-- Off-diagonal variance-sensitivity constant `(1 + 1/s)/s` (replaces `11`). -/
noncomputable def liftKo (s : ℝ) : ℝ := (1 + 1 / s) / s

lemma liftKd_pos {s : ℝ} (hs : 0 < s) : 0 < liftKd s := by unfold liftKd; positivity

lemma liftKo_pos {s : ℝ} (hs : 0 < s) : 0 < liftKo s := by unfold liftKo; positivity

lemma liftK1_pos {s cm : ℝ} (hs : 0 < s) (hcm : 0 < cm) : 0 < liftK1 s cm := by
  unfold liftK1; positivity

lemma liftK3_pos {s cp : ℝ} (hs : 0 < s) (hcp : 0 < cp) : 0 < liftK3 s cp := by
  unfold liftK3; positivity

lemma liftCbad_pos {s cm cp : ℝ} (hs : 0 < s) (hcm : 0 < cm) (hcp : 0 < cp) :
    0 < liftCbad s cm cp := by
  unfold liftCbad
  have := liftK1_pos hs hcm
  have := liftK3_pos hs hcp
  positivity

lemma liftC2_pos {s cp : ℝ} (hs : 0 < s) (hcp : 0 < cp) : 0 < liftC2 s cp := by
  unfold liftC2; positivity

/-! #### Availability, activity, and parameter inequalities -/

lemma LiftHyp.Δpos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) : (0 : ℝ) < (Δ : ℝ) := by
  have h1 := hH.hs
  have h2 := hH.hsΔ
  by_contra hcon
  have h0 : (Δ : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg _)
  rw [h0, mul_zero] at h2
  linarith

lemma LiftHyp.Δnat {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) : 1 ≤ Δ := by
  have h := hH.Δpos
  exact_mod_cast h

lemma LiftHyp.hcp {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) : 0 < cp := lt_of_lt_of_le hH.hcm hH.hcmcp

lemma availCard_ge_sΔ {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    s * (Δ : ℝ) ≤ (availCard F L σ v : ℝ) :=
  availCard_ge_s0 (by linarith [hH.hsΔ]) hH.hL σ v

lemma availCard_sub_one_ge {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    s * (Δ : ℝ) - 1 ≤ (availCard F L σ v : ℝ) - 1 := by
  linarith [availCard_ge_sΔ hH σ v]

/-- `sΔ - 1 ≥ sΔ/2` because `sΔ ≥ 4`. -/
lemma LiftHyp.half_le {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) : s * (Δ : ℝ) / 2 ≤ s * (Δ : ℝ) - 1 := by
  linarith [hH.hsΔ]

lemma LiftHyp.sub_one_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) : 0 < s * (Δ : ℝ) - 1 := by
  linarith [hH.hsΔ]

lemma availCard_sub_one_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    0 < (availCard F L σ v : ℝ) - 1 := by
  linarith [availCard_sub_one_ge hH σ v, hH.hsΔ]

lemma availCard_ge_2_nat {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    2 ≤ availCard F L σ v := by
  have h : (2 : ℝ) ≤ (availCard F L σ v : ℝ) := by linarith [availCard_ge_sΔ hH σ v, hH.hsΔ]
  exact_mod_cast h

lemma pInv_le_inv_sΔ {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    pInv F L σ v ≤ 1 / (s * (Δ : ℝ)) :=
  pInv_le_inv_s0 (by linarith [hH.hsΔ]) hH.hL σ v

lemma Λcap_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (v : V) :
    0 < Λ v :=
  lt_of_lt_of_le (div_pos hH.hcm hH.Δpos) (hH.hΛlo v)

lemma lamTilde_eq_alphaProb_div {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    lamTilde F Λ L σ v = alphaProb F Λ L σ v / ((availCard F L σ v : ℝ) - 1) := by
  have hpos := availCard_sub_one_pos hH σ v
  unfold lamTilde alphaProb
  by_cases h : 1 ≤ ((availCard F L σ v : ℝ) - 1) * Λ v
  · have h' : 1 / ((availCard F L σ v : ℝ) - 1) ≤ Λ v := by
      rw [div_le_iff₀ hpos]; linarith
    rw [min_eq_left h, min_eq_left h']
  · push Not at h
    have h' : Λ v ≤ 1 / ((availCard F L σ v : ℝ) - 1) := by
      rw [le_div_iff₀ hpos]; linarith
    rw [min_eq_right h.le, min_eq_right h', mul_div_cancel_left₀ _ hpos.ne']

lemma alphaProb_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    0 < alphaProb F Λ L σ v := by
  unfold alphaProb
  exact lt_min one_pos (mul_pos (availCard_sub_one_pos hH σ v) (Λcap_pos hH v))

lemma alphaProb_le_one (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (σ : V → C) (v : V) :
    alphaProb F Λ L σ v ≤ 1 :=
  min_le_left _ _

lemma lamTilde_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    0 < lamTilde F Λ L σ v := by
  rw [lamTilde_eq_alphaProb_div hH]
  exact div_pos (alphaProb_pos hH σ v) (availCard_sub_one_pos hH σ v)

lemma lamTilde_le_Λcap (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (σ : V → C) (v : V) :
    lamTilde F Λ L σ v ≤ Λ v :=
  min_le_right _ _

lemma alphaProb_eq_one_of_not_bad {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L' : V → Finset C} (hH : LiftHyp F Δ L' Λ s cm cp θ) (L : V → Finset C) (σ : V → C) (v : V)
    (hgood : ¬ ((availCard F L σ v : ℝ) < (1 + 1 / Λ v))) :
    alphaProb F Λ L σ v = 1 := by
  have hΛ : 0 < Λ v := Λcap_pos hH v
  have hge : 1 + 1 / Λ v ≤ (availCard F L σ v : ℝ) := by linarith
  have hmul : 1 ≤ ((availCard F L σ v : ℝ) - 1) * Λ v := by
    have hsub : 1 / Λ v ≤ (availCard F L σ v : ℝ) - 1 := by linarith
    have := mul_le_mul_of_nonneg_right hsub hΛ.le
    rwa [one_div_mul_cancel hΛ.ne'] at this
  unfold alphaProb
  exact min_eq_left hmul

lemma lamTilde_eq_Λcap_of_bad {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V)
    (hbad : (availCard F L σ v : ℝ) < (1 + 1 / Λ v)) :
    lamTilde F Λ L σ v = Λ v := by
  have hΛ : 0 < Λ v := Λcap_pos hH v
  have ha : 0 < (availCard F L σ v : ℝ) - 1 := availCard_sub_one_pos hH σ v
  have hlt : (availCard F L σ v : ℝ) - 1 < 1 / Λ v := by linarith
  have hle : Λ v ≤ 1 / ((availCard F L σ v : ℝ) - 1) := by
    rw [le_div_iff₀ ha]
    have := mul_lt_mul_of_pos_right hlt hΛ
    rw [one_div_mul_cancel hΛ.ne'] at this
    linarith
  unfold lamTilde
  exact min_eq_right hle

lemma lamTilde_mul_one_sub_birthTilde_le_pInv {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (v : V) :
    lamTilde F Λ L σ v * (1 - birthTilde F Λ L σ v) ≤ pInv F L σ v := by
  have ha1 : 0 < (availCard F L σ v : ℝ) - 1 := availCard_sub_one_pos hH σ v
  have ha : 0 < (availCard F L σ v : ℝ) := by linarith
  have hα0 : 0 < alphaProb F Λ L σ v := alphaProb_pos hH σ v
  have hα1 : alphaProb F Λ L σ v ≤ 1 := alphaProb_le_one F Λ L σ v
  have hlam : lamTilde F Λ L σ v = alphaProb F Λ L σ v / ((availCard F L σ v : ℝ) - 1) :=
    lamTilde_eq_alphaProb_div hH σ v
  have h1lam : 0 < 1 + lamTilde F Λ L σ v := by linarith [lamTilde_pos hH σ v]
  have heq :
      lamTilde F Λ L σ v * (1 - birthTilde F Λ L σ v) =
        alphaProb F Λ L σ v / ((availCard F L σ v : ℝ) - 1 + alphaProb F Λ L σ v) := by
    unfold birthTilde
    rw [hlam]
    have hden : (availCard F L σ v : ℝ) - 1 + alphaProb F Λ L σ v ≠ 0 := by linarith
    field_simp [ha1.ne', hden]
    ring
  rw [heq]
  unfold pInv
  rw [div_le_div_iff₀ (by linarith) ha]
  nlinarith

/-- Same-site availability ratio: `p_i(η) ≤ (1 + 1/s) p_i(σ)` for any two proper colourings
(this replaces the factor `5 = 1 + 1/s` at `s = 1/4` of the 5/4 development). -/
lemma pInv_le_ratio_mul_pInv {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C} (hH : LiftHyp F Δ L Λ s cm cp θ)
    {σ η : V → C} (hσ : σ ∈ Ω F L) (hη : η ∈ Ω F L) (i : V) :
    pInv F L η i ≤ (1 + 1 / s) * pInv F L σ i := by
  have hs := hH.hs
  have haσ_pos : (0 : ℝ) < (availCard F L σ i : ℝ) := Nat.cast_pos.mpr (availCard_pos hσ i)
  have haη_pos : (0 : ℝ) < (availCard F L η i : ℝ) := Nat.cast_pos.mpr (availCard_pos hη i)
  have haσ_le : (availCard F L σ i : ℝ) ≤ ((L i).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (avail_subset_list F L σ i)
  have hd : (F.degree i : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hH.hdeg i
  have hd0 : (0 : ℝ) ≤ (F.degree i : ℝ) := Nat.cast_nonneg _
  have hsub_nat : (L i).card - F.degree i ≤ availCard F L η i := availCard_ge_sub_degree F L η i
  have hLi := hH.hL i
  have hsΔ := hH.hsΔ
  have hdeg_le : F.degree i ≤ (L i).card := by
    have : (F.degree i : ℝ) ≤ ((L i).card : ℝ) := by linarith
    exact_mod_cast this
  have haη_ge : ((L i).card : ℝ) - (F.degree i : ℝ) ≤ (availCard F L η i : ℝ) := by
    have hcast : (((L i).card - F.degree i : ℕ) : ℝ) = ((L i).card : ℝ) - (F.degree i : ℝ) :=
      Nat.cast_sub hdeg_le
    have hsub' : (((L i).card - F.degree i : ℕ) : ℝ) ≤ (availCard F L η i : ℝ) := by
      exact_mod_cast hsub_nat
    linarith
  -- `a_σ ≤ ℓ ≤ (1 + 1/s)(ℓ - d)` because `ℓ - d ≥ sΔ ≥ s d`.
  have hkey : ((L i).card : ℝ) ≤ (1 + 1 / s) * (((L i).card : ℝ) - (F.degree i : ℝ)) := by
    have h1 : s * (F.degree i : ℝ) ≤ ((L i).card : ℝ) - (F.degree i : ℝ) := by
      have : s * (F.degree i : ℝ) ≤ s * (Δ : ℝ) := mul_le_mul_of_nonneg_left hd hs.le
      linarith
    have h2 : (F.degree i : ℝ) ≤ (1 / s) * (((L i).card : ℝ) - (F.degree i : ℝ)) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]; linarith
    linarith
  have hratio : (availCard F L σ i : ℝ) ≤ (1 + 1 / s) * (availCard F L η i : ℝ) := by
    have h1s : (0 : ℝ) ≤ 1 + 1 / s := by positivity
    calc (availCard F L σ i : ℝ) ≤ ((L i).card : ℝ) := haσ_le
      _ ≤ (1 + 1 / s) * (((L i).card : ℝ) - (F.degree i : ℝ)) := hkey
      _ ≤ (1 + 1 / s) * (availCard F L η i : ℝ) := mul_le_mul_of_nonneg_left haη_ge h1s
  unfold pInv
  rw [mul_one_div, div_le_div_iff₀ haη_pos haσ_pos]
  linarith

/-- Exact total conditional probability mass 1 on any `S ⊆ K_c(σ)`. -/
lemma sum_fwdProbOn_eq_one {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ)
    {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {S : Finset V} (hS : S ⊆ Kc c σ) :
    ∑ J ∈ S.powerset, ∑ _η ∈ replaceSet F L c σ J, fwdProbOn F Λ L σ S J = 1 := by
  have hinner : ∀ J ∈ S.powerset,
      ∑ _η ∈ replaceSet F L c σ J, fwdProbOn F Λ L σ S J =
        (∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) * (∏ k ∈ J, alphaProb F Λ L σ k) := by
    intro J hJ
    have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
    rw [Finset.sum_const, nsmul_eq_mul, card_replaceSet hσ (hJS.trans hS)]
    unfold fwdProbOn
    calc
      (∏ i ∈ J, ((availCard F L σ i : ℝ) - 1)) *
          ((∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) * (∏ k ∈ J, lamTilde F Λ L σ k))
          = (∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) *
              ((∏ i ∈ J, ((availCard F L σ i : ℝ) - 1)) * (∏ k ∈ J, lamTilde F Λ L σ k)) := by
            ring
      _ = (∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) *
            (∏ k ∈ J, (((availCard F L σ k : ℝ) - 1) * lamTilde F Λ L σ k)) := by
            rw [Finset.prod_mul_distrib]
      _ = (∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) * (∏ k ∈ J, alphaProb F Λ L σ k) := by
            congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [lamTilde_eq_alphaProb_div hH σ k]
            exact mul_div_cancel₀ _ (availCard_sub_one_pos hH σ k).ne'
  rw [Finset.sum_congr rfl hinner]
  have hprod :
      ∏ k ∈ S, (alphaProb F Λ L σ k + (1 - alphaProb F Λ L σ k)) =
        ∑ J ∈ S.powerset,
          (∏ k ∈ J, alphaProb F Λ L σ k) * (∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) :=
    Finset.prod_add (fun k => alphaProb F Λ L σ k) (fun k => 1 - alphaProb F Λ L σ k) S
  have h1 : ∏ k ∈ S, (alphaProb F Λ L σ k + (1 - alphaProb F Λ L σ k)) = 1 := by
    calc
      ∏ k ∈ S, (alphaProb F Λ L σ k + (1 - alphaProb F Λ L σ k)) = ∏ _k ∈ S, (1 : ℝ) :=
        Finset.prod_congr rfl fun k _ => by ring
      _ = 1 := Finset.prod_const_one
  rw [hprod] at h1
  calc
    ∑ J ∈ S.powerset, (∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) * (∏ k ∈ J, alphaProb F Λ L σ k)
        = ∑ J ∈ S.powerset, (∏ k ∈ J, alphaProb F Λ L σ k) * (∏ k ∈ S \ J, (1 - alphaProb F Λ L σ k)) :=
          Finset.sum_congr rfl fun J _ => mul_comm _ _
    _ = 1 := h1

lemma sum_fwdProb_eq_one {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ)
    {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) :
    ∑ J ∈ (Kc c σ).powerset, ∑ _η ∈ replaceSet F L c σ J, fwdProb F Λ L c σ J = 1 :=
  sum_fwdProbOn_eq_one hH hσ (Finset.Subset.refl _)

lemma fwdProbOn_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (σ : V → C) (S J : Finset V) :
    0 ≤ fwdProbOn F Λ L σ S J := by
  unfold fwdProbOn
  refine mul_nonneg (Finset.prod_nonneg fun k _ => ?_) (Finset.prod_nonneg fun k _ => ?_)
  · linarith [alphaProb_le_one F Λ L σ k]
  · exact (lamTilde_pos hH σ k).le

lemma kcFactor_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (η : V → C) :
    0 ≤ kcFactor F Λ L c η :=
  Finset.prod_nonneg fun k _ => by linarith [alphaProb_le_one F Λ L η k]

lemma fiberLam_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (c : C) (η : V → C) :
    ∀ u : {v // v ∈ Uc F L c η}, 0 < fiberLam F Λ L c η u :=
  fun u => lamTilde_pos hH η u.1

lemma fiberZ_pos {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (c : C) (η : V → C) :
    0 < fiberZ F Λ L c η :=
  hcZ_pos _ (fiberLam_pos hH c η)

lemma bgWeight_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (c : C) (η : V → C) :
    0 ≤ bgWeight F Λ L c η :=
  mul_nonneg (kcFactor_nonneg F Λ L c η) (fiberZ_pos hH c η).le

lemma jointWeight_eq_bgWeight_mul_hcProb {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (c : C) (η : V → C)
    (I : Finset {v // v ∈ Uc F L c η}) :
    jointWeight F Λ L c η I =
      bgWeight F Λ L c η * hcProb (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) I := by
  unfold jointWeight bgWeight hcProb fiberZ
  have hZ : hcZ (F.induce (Uc F L c η : Set V)) (fiberLam F Λ L c η) ≠ 0 :=
    (fiberZ_pos hH c η).ne'
  field_simp [hZ]

lemma jointWeight_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ) (c : C) (η : V → C)
    (I : Finset {v // v ∈ Uc F L c η}) :
    0 ≤ jointWeight F Λ L c η I := by
  rw [jointWeight_eq_bgWeight_mul_hcProb hH]
  exact mul_nonneg (bgWeight_nonneg hH c η)
    (hcProb_nonneg _ (fiberLam_pos hH c η) I)

/-- **Master Disintegration / Reindexing Identity** for the capped ghost-color lift (eq. (4.1)):
summing over background-independent-set pairs `(η, I)` with joint weight `jointWeight` equals
summing over `(σ, J, η)` with forward weight `fwdProb`. -/
theorem sum_joint_eq_sum_fwd (F : SimpleGraph V) [DecidableRel F.Adj] (Λ : V → ℝ)
    (L : V → Finset C) (c : C) (Φ : (V → C) → Finset V → (V → C) → ℝ) :
    ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
        jointWeight F Λ L c η I * Φ (restoreColor c η (liftSet I)) (liftSet I) η =
      ∑ σ ∈ Ω F L, ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
        fwdProb F Λ L c σ J * Φ σ J η := by
  let S₁ := (Ω F L).sigma (fun η => indepSets (F.induce (Uc F L c η : Set V)))
  let S₂ := ((Ω F L).sigma (fun σ => (Kc c σ).powerset)).sigma
    (fun p => replaceSet F L c p.1 p.2)
  have hbij :
      ∑ p ∈ S₁, jointWeight F Λ L c p.1 p.2 *
          Φ (restoreColor c p.1 (liftSet p.2)) (liftSet p.2) p.1 =
      ∑ q ∈ S₂, fwdProb F Λ L c q.1.1 q.1.2 * Φ q.1.1 q.1.2 q.2 := by
    refine Finset.sum_bij
      (fun p _ => ⟨⟨restoreColor c p.1 (liftSet p.2), liftSet p.2⟩, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨η, I⟩ hp
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
      refine ⟨⟨restoreColor_mem_Ω hp.1 hp.2, ?_⟩, ?_⟩
      · rw [Kc_restoreColor]; exact Finset.subset_union_right
      · rw [mem_replaceSet_iff]
        refine ⟨fun i hi => ?_, fun i hi => (restoreColor_notMem c η (liftSet I) hi).symm⟩
        have hiU : i ∈ Uc F L c η := liftSet_subset I hi
        rw [Finset.mem_erase]
        refine ⟨((mem_Uc_iff F L c η i).mp hiU).1, ?_⟩
        rw [avail_restoreColor_eq hp.2 (Finset.mem_union_right _ hi)]
        exact self_mem_avail hp.1 i
    · rintro ⟨η₁, I₁⟩ _ ⟨η₂, I₂⟩ _ hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      rcases hEq with ⟨⟨_, hlift⟩, hη⟩
      subst hη
      have hI : I₁ = I₂ := by
        rw [← pullSet_liftSet I₁, ← pullSet_liftSet I₂, hlift]
      subst hI; rfl
    · rintro ⟨⟨σ, J⟩, η⟩ hq
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_powerset] at hq ⊢
      rcases hq with ⟨⟨hσ, hJ⟩, hη⟩
      have hJU : J ⊆ Uc F L c η := subset_Uc_of_mem_replaceSet hσ hJ hη
      refine ⟨⟨η, pullSet (Uc F L c η) J⟩,
        ⟨replaceSet_mem_Ω hσ hJ hη, pullSet_mem_indepSets_of_mem_replaceSet hσ hJ⟩, ?_⟩
      simp only [liftSet_pullSet hJU, restoreColor_of_mem_replaceSet hJ hη]
    · rintro ⟨η, I⟩ hp
      simp only [S₁, Finset.mem_sigma] at hp
      congr 1
      unfold jointWeight fwdProb fwdProbOn kcFactor hcWeight
      have hKc : Kc c (restoreColor c η (liftSet I)) \ liftSet I = Kc c η := by
        rw [Kc_restoreColor]
        exact Finset.union_sdiff_cancel_right (disjoint_Kc_liftSet I)
      rw [hKc]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hav := availCard_restoreColor_eq hp.2 (Finset.mem_union_left _ hk)
        simp only [alphaProb, hav]
      · have hprod_map :
            ∏ k ∈ liftSet I, lamTilde F Λ L (restoreColor c η (liftSet I)) k =
              ∏ u ∈ I, lamTilde F Λ L (restoreColor c η (liftSet I)) u.1 := by
          unfold liftSet; rw [Finset.prod_map]; rfl
        rw [hprod_map]
        refine Finset.prod_congr rfl fun u hu => ?_
        have hav := availCard_restoreColor_eq hp.2
          (Finset.mem_union_right _ ((mem_liftSet_iff I u.1).mpr ⟨u.2, hu⟩))
        unfold fiberLam lamTilde
        rw [hav]
  have h1 :
      ∑ p ∈ S₁, jointWeight F Λ L c p.1 p.2 *
          Φ (restoreColor c p.1 (liftSet p.2)) (liftSet p.2) p.1 =
        ∑ η ∈ Ω F L, ∑ I ∈ indepSets (F.induce (Uc F L c η : Set V)),
          jointWeight F Λ L c η I * Φ (restoreColor c η (liftSet I)) (liftSet I) η := by
    dsimp only [S₁]; rw [Finset.sum_sigma']
  have h2 :
      ∑ q ∈ S₂, fwdProb F Λ L c q.1.1 q.1.2 * Φ q.1.1 q.1.2 q.2 =
        ∑ σ ∈ Ω F L, ∑ J ∈ (Kc c σ).powerset, ∑ η ∈ replaceSet F L c σ J,
          fwdProb F Λ L c σ J * Φ σ J η := by
    dsimp only [S₂]
    rw [Finset.sum_sigma', Finset.sum_sigma']
  rw [← h1, ← h2]
  exact hbij

/-- Single-site factorization of `fwdProbOn` when inserting `i`. -/
lemma fwdProbOn_insert {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    (σ : V → C) {S J' : Finset V} {i : V} (hiJ : i ∉ J') :
    fwdProbOn F Λ L σ S (insert i J') =
      lamTilde F Λ L σ i * fwdProbOn F Λ L σ (S.erase i) J' := by
  unfold fwdProbOn
  have hsdiff : S \ insert i J' = S.erase i \ J' := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  rw [hsdiff, Finset.prod_insert hiJ]
  ring

lemma fwdProbOn_notMem {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    (σ : V → C) {S J' : Finset V} {i : V} (hi : i ∈ S) (hiJ : i ∉ J') :
    fwdProbOn F Λ L σ S J' =
      (1 - alphaProb F Λ L σ i) * fwdProbOn F Λ L σ (S.erase i) J' := by
  unfold fwdProbOn
  have hsdiff : S \ J' = insert i (S.erase i \ J') := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki; simp [hi, hiJ]
    · simp [hki]
  have hnot : i ∉ S.erase i \ J' := by simp
  rw [hsdiff, Finset.prod_insert hnot]
  ring

/-- **Single-Site Recoloring Identity for `liftFc`**: recoloring a `c`-site `i` of `σ` to
`b ∈ A_i^{-c}(σ)` produces the exact same erasure distribution on the remaining `c`-sites
with site `i` set to `b`. -/
lemma liftFc_recolor {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {f : (V → C) → ℝ} {c : C} {σ : V → C} (hσ : σ ∈ Ω F L)
    {i : V} (hi : σ i = c) {b : C} (hb : b ∈ (avail F L σ i).erase c) :
    liftFc F Λ L f c (recolor σ i b) =
      ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
        fwdProbOn F Λ L σ ((Kc c σ).erase i) J' * fiberMean F Λ L c f (recolor η' i b) := by
  have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
  have hKc : Kc c (recolor σ i b) = (Kc c σ).erase i := by
    ext k
    simp only [mem_Kc_iff, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki; simp [recolor, hbc]
    · simp [recolor, hki]
  have hnotAdj : ∀ k ∈ (Kc c σ).erase i, ¬ F.Adj i k := by
    intro k hk hadj
    rw [mem_Ω_iff] at hσ
    have hkσ : σ k = c := (mem_Kc_iff c σ k).mp (Finset.mem_of_mem_erase hk)
    exact hσ.2 i k hadj (hi.trans hkσ.symm)
  unfold liftFc fwdProb
  rw [hKc]
  refine Finset.sum_congr rfl fun J' hJ' => ?_
  have hJ'sub : J' ⊆ (Kc c σ).erase i := Finset.mem_powerset.mp hJ'
  have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (hJ'sub h)).1 rfl
  have hprob :
      fwdProbOn F Λ L (recolor σ i b) ((Kc c σ).erase i) J' =
        fwdProbOn F Λ L σ ((Kc c σ).erase i) J' := by
    unfold fwdProbOn
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hav := availCard_recolor_nonadj L (hnotAdj k (Finset.mem_sdiff.mp hk).1) σ b
      simp only [alphaProb, hav]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hav := availCard_recolor_nonadj L (hnotAdj k (hJ'sub hk)) σ b
      simp only [lamTilde, hav]
  rw [hprob]
  refine Finset.sum_bij (fun η _ => recolor η i c) ?_ ?_ ?_ ?_
  · intro η hη
    rw [mem_replaceSet_iff] at hη ⊢
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have hki : k ≠ i := fun hEq => hiJ' (hEq ▸ hk)
      have hav := avail_recolor_nonadj L (hnotAdj k (hJ'sub hk)) σ b
      have hkη := hη.1 k hk
      rw [hav] at hkη
      simpa [recolor, hki] using hkη
    · by_cases hki : k = i
      · subst hki; simp [recolor, hi]
      · have hkη := hη.2 k hk
        simpa [recolor, hki] using hkη
  · intro η₁ hη₁ η₂ hη₂ hEq
    rw [mem_replaceSet_iff] at hη₁ hη₂
    ext v
    by_cases hv : v = i
    · subst hv
      rw [hη₁.2 v hiJ', hη₂.2 v hiJ']
    · have := congrFun hEq v
      simpa [recolor, hv] using this
  · intro η' hη'
    rw [mem_replaceSet_iff] at hη'
    refine ⟨recolor η' i b, ?_, ?_⟩
    · rw [mem_replaceSet_iff]
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have hki : k ≠ i := fun hEq => hiJ' (hEq ▸ hk)
        have hav := avail_recolor_nonadj L (hnotAdj k (hJ'sub hk)) σ b
        rw [hav]
        simpa [recolor, hki] using hη'.1 k hk
      · by_cases hki : k = i
        · subst hki; simp [recolor]
        · simpa [recolor, hki] using hη'.2 k hk
    · ext v
      by_cases hv : v = i
      · subst hv; rw [hη'.2 v hiJ', hi]; simp [recolor]
      · simp [recolor, hv]
  · intro η hη
    rw [mem_replaceSet_iff] at hη
    congr 2
    ext v
    by_cases hv : v = i
    · subst hv; rw [hη.2 v hiJ']; simp [recolor]
    · simp [recolor, hv]

/-- **Exact Single-Site Mean Difference Identity**:
`f_c(σ) - E_i^{-c} f_c(σ)` factors through `1 - α_i(σ)`. -/
lemma liftFc_sub_EvMinusC {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {L : V → Finset C}
    (hH : LiftHyp F Δ L Λ s cm cp θ)
    (f : (V → C) → ℝ) {c : C} {σ : V → C} (hσ : σ ∈ Ω F L) {i : V} (hi : σ i = c) :
    liftFc F Λ L f c σ - EvMinusC F L i c (liftFc F Λ L f c) σ =
      (1 - alphaProb F Λ L σ i) *
        ∑ J' ∈ ((Kc c σ).erase i).powerset, ∑ η' ∈ replaceSet F L c σ J',
          ∑ b ∈ (avail F L σ i).erase c,
            (fwdProbOn F Λ L σ ((Kc c σ).erase i) J' / ((availCard F L σ i : ℝ) - 1)) *
              (fiberMean F Λ L c f η' - fiberMean F Λ L c f (recolor η' i b)) := by
  have hiKc : i ∈ Kc c σ := (mem_Kc_iff c σ i).mpr hi
  have ha1 : (availCard F L σ i : ℝ) - 1 ≠ 0 := (availCard_sub_one_pos hH σ i).ne'
  have hmemc : c ∈ avail F L σ i := hi ▸ self_mem_avail hσ i
  have hcard_erase : (((avail F L σ i).erase c).card : ℝ) = (availCard F L σ i : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hmemc]
    have hpos : 1 ≤ availCard F L σ i := availCard_pos hσ i
    change ((availCard F L σ i - 1 : ℕ) : ℝ) = (availCard F L σ i : ℝ) - 1
    rw [Nat.cast_sub hpos, Nat.cast_one]
  set S' := (Kc c σ).erase i
  set M0 : ℝ :=
    ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
      fwdProbOn F Λ L σ S' J' * fiberMean F Λ L c f η'
  set M1 : ℝ :=
    (∑ b ∈ (avail F L σ i).erase c,
      ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
        fwdProbOn F Λ L σ S' J' * fiberMean F Λ L c f (recolor η' i b)) /
      ((availCard F L σ i : ℝ) - 1)
  have hEv : EvMinusC F L i c (liftFc F Λ L f c) σ = M1 := by
    unfold EvMinusC
    rw [if_pos hi]
    dsimp only [M1]
    refine congrArg (· / ((availCard F L σ i : ℝ) - 1)) ?_
    refine Finset.sum_congr rfl fun b hb => liftFc_recolor hσ hi hb
  have hfc : liftFc F Λ L f c σ = (1 - alphaProb F Λ L σ i) * M0 + alphaProb F Λ L σ i * M1 := by
    unfold liftFc fwdProb
    rw [sum_powerset_split (Kc c σ) hiKc]
    congr 1
    · dsimp only [M0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J' hJ' => ?_
      have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [fwdProbOn_notMem L σ hiKc hiJ']
      ring
    · have hterm2 :
          ∑ J' ∈ S'.powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
            fwdProbOn F Λ L σ (Kc c σ) (insert i J') * fiberMean F Λ L c f η =
          lamTilde F Λ L σ i *
            ∑ b ∈ (avail F L σ i).erase c,
              ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
                fwdProbOn F Λ L σ S' J' * fiberMean F Λ L c f (recolor η' i b) := by
        have h1 :
            ∑ J' ∈ S'.powerset, ∑ η ∈ replaceSet F L c σ (insert i J'),
              fwdProbOn F Λ L σ (Kc c σ) (insert i J') * fiberMean F Λ L c f η =
            ∑ J' ∈ S'.powerset, ∑ b ∈ (avail F L σ i).erase c, ∑ η' ∈ replaceSet F L c σ J',
              lamTilde F Λ L σ i *
                (fwdProbOn F Λ L σ S' J' * fiberMean F Λ L c f (recolor η' i b)) := by
          refine Finset.sum_congr rfl fun J' hJ' => ?_
          have hiJ' : i ∉ J' := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ' h)).1 rfl
          rw [sum_replaceSet_insert hiKc hiJ']
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun η' _ => ?_
          rw [fwdProbOn_insert L σ hiJ']
          ring
        rw [h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [Finset.mul_sum]
      rw [hterm2, lamTilde_eq_alphaProb_div hH σ i]
      dsimp only [M1]
      ring
  have hdiff : liftFc F Λ L f c σ - EvMinusC F L i c (liftFc F Λ L f c) σ =
      (1 - alphaProb F Λ L σ i) * (M0 - M1) := by
    rw [hfc, hEv]; ring
  rw [hdiff]
  congr 1
  have hM0 :
      M0 = ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
        ∑ _b ∈ (avail F L σ i).erase c,
          (fwdProbOn F Λ L σ S' J' / ((availCard F L σ i : ℝ) - 1)) * fiberMean F Λ L c f η' := by
    dsimp only [M0]
    refine Finset.sum_congr rfl fun J' _ => Finset.sum_congr rfl fun η' _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
    field_simp [ha1]
  have hM1 :
      M1 = ∑ J' ∈ S'.powerset, ∑ η' ∈ replaceSet F L c σ J',
        ∑ b ∈ (avail F L σ i).erase c,
          (fwdProbOn F Λ L σ S' J' / ((availCard F L σ i : ℝ) - 1)) *
            fiberMean F Λ L c f (recolor η' i b) := by
    dsimp only [M1]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun J' _ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun η' _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hM0, hM1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η' _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

end LiftProperties

end ColoringTriangleFree
