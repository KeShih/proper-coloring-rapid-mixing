import ColoringTriangleFree.OrderedPsi

/-!
# Section 6 (general graphs): the numbers `p_z`, `B_z`, types and refined thresholds

* `p_mono`, `B_anti`, `B_zero`, `B_last`: `1 = p_0 ≤ ⋯ ≤ p_112 = ψ(1/s)`,
  `b_max = B_0 ≥ ⋯ ≥ B_112 = s`.
* `Setting`: the standing hypotheses on `(F, Δ, b, typ)`.
* `refined_thresholds`: `B_{z+1} ≤ b_v ≤ b*_v ≤ B_z` (Lemma "Refined thresholds").
* `capG_bounds`: `2/Δ ≤ Λ_v ≤ 7/Δ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.OC

section WitnessFacts

variable (W : Witness)

lemma ς_nonneg (z : Fin 113) : 0 ≤ W.ς z := by
  have := W.ς_strictMono.monotone (Fin.zero_le z)
  rwa [W.ς_zero] at this

lemma ς_le_one (z : Fin 113) : W.ς z ≤ 1 := by
  have := W.ς_strictMono.monotone (Fin.le_last z)
  rwa [W.ς_last] at this

lemma p_mono {z z' : Fin 113} (h : z ≤ z') : W.p z ≤ W.p z' := by
  unfold Witness.p
  exact psiFun_mono (div_nonneg (ς_nonneg W z) sG_pos.le)
    (div_le_div_of_nonneg_right (W.ς_strictMono.monotone h) sG_pos.le)

lemma B_of_le {p p' : ℝ} (h : p ≤ p') :
    QG * Real.exp (-p' / QG) ≤ QG * Real.exp (-p / QG) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) QG_pos.le
  exact div_le_div_of_nonneg_right (by linarith) QG_pos.le

lemma B_anti {z z' : Fin 113} (h : z ≤ z') : W.B z' ≤ W.B z := by
  unfold Witness.B
  exact B_of_le (p_mono W h)

lemma p_zero : W.p 0 = 1 := by
  unfold Witness.p
  rw [W.ς_zero, zero_div, psiFun_zero]

lemma B_zero : W.B 0 = bMax sG := by
  unfold Witness.B
  rw [p_zero, bMax_eq]

lemma B_last : W.B (Fin.last 112) = sG := by
  unfold Witness.B Witness.p
  rw [W.ς_last, psiFun_inv_s]
  have hQ := QG_pos
  have hs := sG_pos
  have e : -(QG * Real.log (QG / sG)) / QG = -Real.log (QG / sG) := by
    field_simp
  rw [e, Real.exp_neg, Real.exp_log (div_pos hQ hs)]
  field_simp

lemma B_ge (z : Fin 113) : sG ≤ W.B z := by
  have := B_anti W (Fin.le_last z)
  rwa [B_last] at this

lemma B_le (z : Fin 113) : W.B z ≤ bMax sG := by
  have := B_anti W (Fin.zero_le z)
  rwa [B_zero] at this

lemma B_pos (z : Fin 113) : 0 < W.B z := lt_of_lt_of_le sG_pos (B_ge W z)

lemma B_succ_le_castSucc (z : Fin 112) : W.B z.succ ≤ W.B z.castSucc :=
  B_anti W (Fin.castSucc_lt_succ).le

lemma gap_nonneg (j : Fin 112) : 0 ≤ W.gap j := by
  unfold Witness.gap
  have h1 := B_ge W j.succ
  have h2 : 1 / W.B j.succ ≤ 1 / sG := one_div_le_one_div_of_le sG_pos h1
  linarith

end WitnessFacts

section SettingFacts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The standing hypotheses of Section 6 on `(F, Δ, b, typ)`. -/
structure Setting (W : Witness) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (b : V → ℝ) (typ : V → Fin 112) : Prop where
  hΔ : 0 < Δ
  hdeg : ∀ v, F.degree v ≤ Δ
  hfix : IsThresholdFixedPoint sG F Δ b
  htyp : IsTypeAssignment W F Δ b typ

variable {W : Witness} {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
  {b : V → ℝ} {typ : V → Fin 112}

namespace Setting

lemma Δpos (hS : Setting W F Δ b typ) : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hS.hΔ

lemma b_ge (hS : Setting W F Δ b typ) (v : V) : sG ≤ b v := (hS.hfix.1 v).1

lemma b_le_bMax (hS : Setting W F Δ b typ) (v : V) : b v ≤ bMax sG := (hS.hfix.1 v).2

lemma b_pos (hS : Setting W F Δ b typ) (v : V) : 0 < b v := lt_of_lt_of_le sG_pos (hS.b_ge v)

lemma b_eq (hS : Setting W F Δ b typ) (v : V) :
    b v = QG * Real.exp (-(PiMap F Δ b v) / QG) := (hS.hfix.2 v).symm

lemma inv_b (hS : Setting W F Δ b typ) (v : V) :
    1 / b v = (1 / QG) * Real.exp (PiMap F Δ b v / QG) := by
  have hQ := QG_pos
  have h := hS.b_eq v
  have e : -(PiMap F Δ b v) / QG = -(PiMap F Δ b v / QG) := by ring
  rw [h, e, Real.exp_neg]
  have := Real.exp_pos (PiMap F Δ b v / QG)
  field_simp

lemma B_succ_le_b (hS : Setting W F Δ b typ) (v : V) : W.B (typ v).succ ≤ b v := by
  rw [hS.b_eq v]
  unfold Witness.B
  exact B_of_le (hS.htyp v).2

lemma b_le_B (hS : Setting W F Δ b typ) (v : V) : b v ≤ W.B (typ v).castSucc := by
  rw [hS.b_eq v]
  unfold Witness.B
  exact B_of_le (hS.htyp v).1

lemma gap_le (hS : Setting W F Δ b typ) (v : V) : W.gap (typ v) ≤ 1 / sG - 1 / b v := by
  unfold Witness.gap
  have h1 := hS.B_succ_le_b v
  have h2 : 1 / b v ≤ 1 / W.B (typ v).succ := one_div_le_one_div_of_le (B_pos W _) h1
  linarith

lemma gamma_nonneg (hS : Setting W F Δ b typ) (v : V) : 0 ≤ 1 / sG - 1 / b v :=
  (gap_nonneg W (typ v)).trans (hS.gap_le v)

lemma b_le_bStar (hS : Setting W F Δ b typ) (v : V) : b v ≤ bStar W F Δ b typ v := by
  unfold bStar
  split_ifs with h
  · exact le_min (hS.b_le_B v) (le_max_left _ _)
  · exact le_rfl

lemma bStar_le_B (hS : Setting W F Δ b typ) (v : V) :
    bStar W F Δ b typ v ≤ W.B (typ v).castSucc := by
  unfold bStar
  split_ifs with h
  · exact min_le_left _ _
  · exact hS.b_le_B v

/-- **Lemma "Refined thresholds"**, first part: `B_{z+1} ≤ b_v ≤ b*_v ≤ B_z`. -/
theorem refined_thresholds (hS : Setting W F Δ b typ) (v : V) :
    W.B (typ v).succ ≤ b v ∧ b v ≤ bStar W F Δ b typ v ∧
      bStar W F Δ b typ v ≤ W.B (typ v).castSucc :=
  ⟨hS.B_succ_le_b v, hS.b_le_bStar v, hS.bStar_le_B v⟩

lemma B_succ_le_bStar (hS : Setting W F Δ b typ) (v : V) :
    W.B (typ v).succ ≤ bStar W F Δ b typ v := (hS.B_succ_le_b v).trans (hS.b_le_bStar v)

lemma sG_le_bStar (hS : Setting W F Δ b typ) (v : V) : sG ≤ bStar W F Δ b typ v :=
  (hS.b_ge v).trans (hS.b_le_bStar v)

lemma bStar_le_bMax (hS : Setting W F Δ b typ) (v : V) : bStar W F Δ b typ v ≤ bMax sG :=
  (hS.bStar_le_B v).trans (B_le W _)

lemma bStar_sub_pos (hS : Setting W F Δ b typ) (v : V) : 0 < bStar W F Δ b typ v - deltaG := by
  have := hS.sG_le_bStar v
  have := sG_sub_delta_pos
  linarith

/-- For a vertex of degree `Δ` and `X ⊆ N(v)`: `min{B_z, D_v(X)} ≤ b*_v`. -/
lemma min_subsetThreshold_le_bStar (hS : Setting W F Δ b typ) {v : V} (hv : F.degree v = Δ)
    {X : Finset V} (hX : X ⊆ F.neighborFinset v) :
    min (W.B (typ v).castSucc) (subsetThreshold sG F Δ b X) ≤ bStar W F Δ b typ v := by
  unfold bStar
  rw [if_pos hv]
  refine min_le_min le_rfl (le_max_of_le_right ?_)
  exact Finset.le_sup' (fun X => subsetThreshold sG F Δ b X) (Finset.mem_powerset.mpr hX)

/-- **Lemma "Refined thresholds"**, second part: `2/Δ ≤ Λ_v ≤ 7/Δ`. -/
theorem capG_bounds (hS : Setting W F Δ b typ) (v : V) :
    2 / (Δ : ℝ) ≤ capG W F Δ b typ v ∧ capG W F Δ b typ v ≤ 7 / (Δ : ℝ) := by
  have hΔ := hS.Δpos
  have h1 := hS.sG_le_bStar v
  have h2 := hS.bStar_le_bMax v
  have h3 := bMax_lt_half
  have h4 := sG_sub_delta
  have h5 := deltaG_pos
  have hpos := hS.bStar_sub_pos v
  unfold capG
  constructor
  · rw [div_le_div_iff₀ hΔ (mul_pos hΔ hpos)]
    nlinarith
  · rw [div_le_div_iff₀ (mul_pos hΔ hpos) hΔ]
    nlinarith

/-- `Λ_v ≤ 1/(Δ (s - δ))`. -/
lemma capG_le (hS : Setting W F Δ b typ) (v : V) :
    capG W F Δ b typ v ≤ 1 / ((Δ : ℝ) * (sG - deltaG)) := by
  have hΔ := hS.Δpos
  have h1 := hS.sG_le_bStar v
  unfold capG
  refine one_div_le_one_div_of_le (mul_pos hΔ sG_sub_delta_pos) ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hΔ.le

end Setting

end SettingFacts

end ColoringTriangleFree.OC
