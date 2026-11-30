import ColoringTriangleFree.GeneralSetup
import ColoringTriangleFree.Semantics

/-!
# Theorem A (general graphs): assembly

`theorem_A_of_components` derives the conclusion of Theorem A (`TheoremAStatement`) from

* Proposition F(1) (`FixedPointStatement`, existence of the fixed-point thresholds),
* Proposition F(2), F(3) (`AdmissibleFixedPoint`, `AdmissibleSubset`),
* the hard-core gap for the caps of Section 6 (`HCGeneral W`, which follows from Proposition N),

via Theorem C (`comparison_theorem`), the padding Lemma C3 and the mixing-time bound.  This file
contains no analysis of its own: it is the proof of Theorem A in Subsection "Contraction and the
proof of Theorem A" of the paper, together with the admissibility part of Lemma "Refined
thresholds".
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

/-- `ψ ≥ 1` on `[0, ∞)`. -/
lemma psiFun_ge_one {y : ℝ} (hy : 0 ≤ y) : 1 ≤ psiFun y := by
  unfold psiFun
  split_ifs with h0
  · exact le_rfl
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    have h1 : 1 - (1 + y)⁻¹ ≤ Real.log (1 + y) := Real.one_sub_inv_le_log_of_pos (by linarith)
    have h2 : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp; ring
    rw [h2] at h1
    rw [le_div_iff₀ hypos, one_mul]
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + y)
    have h4 : (1 + y) * (y / (1 + y)) = y := by field_simp
    linarith

/-- `ψ(1/s) = Q ln(Q/s)` with `Q = 1 + s`. -/
lemma psiFun_inv (s : ℝ) (hs : 0 < s) : psiFun (1 / s) = (1 + s) * Real.log ((1 + s) / s) := by
  unfold psiFun
  have h0 : (1 : ℝ) / s ≠ 0 := by positivity
  rw [if_neg h0]
  have h1 : 1 + 1 / s = (1 + s) / s := by field_simp; ring
  rw [h1]
  field_simp

lemma sG_pos : 0 < sG := by unfold sG; norm_num
lemma sG_lt_one : sG < 1 := by unfold sG; norm_num
lemma deltaG_pos : 0 < deltaG := by unfold deltaG; norm_num
lemma sG_sub_deltaG_pos : 0 < sG - deltaG := by unfold sG deltaG; norm_num

/-- `s ≤ b_max = Q e^{-1/Q}`. -/
lemma le_bMax (s : ℝ) (hs : 0 < s) : s ≤ bMax s := by
  unfold bMax
  have h1 : -1 / (1 + s) + 1 ≤ Real.exp (-1 / (1 + s)) := Real.add_one_le_exp _
  have h2 : (1 + s) * (-1 / (1 + s) + 1) = s := by field_simp; ring
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + s)
  linarith

section Admissibility

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Admissibility is monotone: a smaller threshold with a larger constant is admissible. -/
lemma Admissible.mono {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C} {Δ : ℕ}
    {v : V} {b b' C₀ C₁ : ℝ} (h : Admissible F L Δ v b C₀) (hb : b' ≤ b) (hC : C₀ ≤ C₁) :
    Admissible F L Δ v b' C₁ := by
  intro g
  have hD : 0 ≤ finInner (Ω F L) g (Lop F L g) / (Δ : ℝ) + finNormSq (Ω F L) g / (Δ : ℝ) ^ 2 := by
    have h1 : 0 ≤ finInner (Ω F L) g (Lop F L g) := by
      rw [finInner_Lop_eq_sum_normSq]
      exact Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _
    have h2 : 0 ≤ finNormSq (Ω F L) g := finNormSq_nonneg _ _
    positivity
  have hmono : finE (Ω F L) (fun σ =>
        if (availCard F L σ v : ℝ) < 1 + b' * (Δ : ℝ) then (g σ) ^ 2 else 0) ≤
      finE (Ω F L) (fun σ =>
        if (availCard F L σ v : ℝ) < 1 + b * (Δ : ℝ) then (g σ) ^ 2 else 0) := by
    refine finE_mono (Ω F L) fun σ _ => ?_
    have hle : 1 + b' * (Δ : ℝ) ≤ 1 + b * (Δ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg Δ : (0 : ℝ) ≤ (Δ : ℝ))
      linarith
    by_cases h1 : (availCard F L σ v : ℝ) < 1 + b' * (Δ : ℝ)
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hle)]
    · rw [if_neg h1]
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  exact hmono.trans ((h g).trans (mul_le_mul_of_nonneg_right hC hD))

end Admissibility

section FixedPointFacts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a fixed point, `Π_v = Q ln(Q/b_v)`. -/
lemma PiMap_eq_of_fixedPoint {s : ℝ} (hs : 0 < s) {F : SimpleGraph V} [DecidableRel F.Adj]
    {Δ : ℕ} {b : V → ℝ} (hb : IsThresholdFixedPoint s F Δ b) (v : V) :
    PiMap F Δ b v = (1 + s) * Real.log ((1 + s) / b v) := by
  have hbv := hb.2 v
  have hbpos : 0 < b v := lt_of_lt_of_le hs (hb.1 v).1
  have hQ : (0 : ℝ) < 1 + s := by linarith
  unfold PhiMap at hbv
  have h1 : Real.exp (-(PiMap F Δ b v) / (1 + s)) = b v / (1 + s) := by
    rw [eq_div_iff hQ.ne', mul_comm]; exact hbv
  have h2 : -(PiMap F Δ b v) / (1 + s) = Real.log (b v / (1 + s)) := by
    rw [← h1, Real.log_exp]
  have h3 : Real.log ((1 + s) / b v) = -Real.log (b v / (1 + s)) := by
    rw [← Real.log_inv, inv_div]
  rw [h3, ← h2]
  field_simp

/-- At a fixed point in the box, `1 ≤ Π_v ≤ ψ(1/s)`. -/
lemma PiMap_bounds_of_fixedPoint {s : ℝ} (hs : 0 < s) {F : SimpleGraph V} [DecidableRel F.Adj]
    {Δ : ℕ} {b : V → ℝ} (hb : IsThresholdFixedPoint s F Δ b) (v : V) :
    1 ≤ PiMap F Δ b v ∧ PiMap F Δ b v ≤ psiFun (1 / s) := by
  have hbpos : 0 < b v := lt_of_lt_of_le hs (hb.1 v).1
  have hQ : (0 : ℝ) < 1 + s := by linarith
  rw [PiMap_eq_of_fixedPoint hs hb v, psiFun_inv s hs]
  constructor
  · -- `b_v ≤ Q e^{-1/Q}` gives `ln(Q/b_v) ≥ 1/Q`
    have h1 : b v ≤ (1 + s) * Real.exp (-1 / (1 + s)) := (hb.1 v).2
    have h2 : Real.exp (1 / (1 + s)) ≤ (1 + s) / b v := by
      rw [le_div_iff₀ hbpos]
      have h3 : Real.exp (1 / (1 + s)) * Real.exp (-1 / (1 + s)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have h4 : Real.exp (1 / (1 + s)) * b v ≤
          Real.exp (1 / (1 + s)) * ((1 + s) * Real.exp (-1 / (1 + s))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      calc Real.exp (1 / (1 + s)) * b v ≤
            Real.exp (1 / (1 + s)) * ((1 + s) * Real.exp (-1 / (1 + s))) := h4
        _ = (1 + s) * (Real.exp (1 / (1 + s)) * Real.exp (-1 / (1 + s))) := by ring
        _ = 1 + s := by rw [h3, mul_one]
    have h5 : 1 / (1 + s) ≤ Real.log ((1 + s) / b v) := by
      rw [Real.le_log_iff_exp_le (div_pos hQ hbpos)]; exact h2
    have h6 := mul_le_mul_of_nonneg_left h5 hQ.le
    have h7 : (1 + s) * (1 / (1 + s)) = 1 := by field_simp
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ hQ.le
    refine Real.log_le_log (div_pos hQ hbpos) ?_
    exact div_le_div_of_nonneg_left hQ.le hs (hb.1 v).1

end FixedPointFacts

section Types

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma Witness.p_zero (W : Witness) : W.p 0 = 1 := by
  unfold Witness.p
  rw [W.ς_zero, zero_div]
  simp [psiFun]

lemma Witness.p_last (W : Witness) : W.p (Fin.last 112) = psiFun (1 / sG) := by
  unfold Witness.p
  rw [W.ς_last]

/-- Every vertex has a type: there is `z < 112` with `p_z ≤ Π_v ≤ p_{z+1}`. -/
lemma exists_type (W : Witness) {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ psiFun (1 / sG)) :
    ∃ z : Fin 112, W.p z.castSucc ≤ x ∧ x ≤ W.p z.succ := by
  classical
  let A : Finset (Fin 112) := Finset.univ.filter (fun z => W.p z.castSucc ≤ x)
  have hA : A.Nonempty := ⟨0, by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (0 : Fin 112).castSucc = (0 : Fin 113) := rfl
    rw [this, W.p_zero]; exact h1⟩
  let z := A.max' hA
  have hzA : z ∈ A := Finset.max'_mem A hA
  refine ⟨z, (Finset.mem_filter.mp hzA).2, ?_⟩
  by_cases hlast : (z : ℕ) = 111
  · have : z.succ = Fin.last 112 := by
      apply Fin.ext
      simp [Fin.val_succ, hlast]
    rw [this, W.p_last]; exact h2
  · have hlt : (z : ℕ) + 1 < 112 := by have := z.2; omega
    let z' : Fin 112 := ⟨(z : ℕ) + 1, hlt⟩
    have hz' : z'.castSucc = z.succ := by
      apply Fin.ext; simp [z', Fin.val_succ]
    by_contra hcon
    push Not at hcon
    have hz'A : z' ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hz']; exact hcon.le
    have hle : z' ≤ z := Finset.le_max' A z' hz'A
    have : (z' : ℕ) ≤ (z : ℕ) := hle
    simp [z'] at this

end Types

section Refined

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B_z ≤ b_max` for every `z`. -/
lemma Witness.B_le_bMax (W : Witness) (z : Fin 113) : W.B z ≤ bMax sG := by
  unfold Witness.B bMax QG
  have hQ : (0 : ℝ) < 1 + sG := by linarith [sG_pos]
  refine mul_le_mul_of_nonneg_left ?_ hQ.le
  refine Real.exp_le_exp.mpr ?_
  have hς : 0 ≤ W.ς z := by
    have := W.ς_strictMono.monotone (Fin.zero_le z)
    rw [W.ς_zero] at this; exact this
  have hp : 1 ≤ W.p z := psiFun_ge_one (div_nonneg hς sG_pos.le)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right hp hQ.le

/-- A vertex of type `z` has `b_v ≤ B_z`. -/
lemma b_le_B_of_type (W : Witness) {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {b : V → ℝ} {typ : V → Fin 112} (hb : IsThresholdFixedPoint sG F Δ b)
    (htyp : IsTypeAssignment W F Δ b typ) (v : V) : b v ≤ W.B (typ v).castSucc := by
  have hQ : (0 : ℝ) < 1 + sG := by linarith [sG_pos]
  rw [← hb.2 v]
  unfold PhiMap Witness.B QG
  refine mul_le_mul_of_nonneg_left ?_ hQ.le
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (htyp v).1 hQ.le

/-- `b_v ≤ b*_v ≤ b_max`. -/
lemma bStar_bounds (W : Witness) {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
    {b : V → ℝ} {typ : V → Fin 112} (hb : IsThresholdFixedPoint sG F Δ b)
    (htyp : IsTypeAssignment W F Δ b typ) (v : V) :
    b v ≤ bStar W F Δ b typ v ∧ bStar W F Δ b typ v ≤ bMax sG := by
  unfold bStar
  split_ifs with hdeg
  · exact ⟨le_min (b_le_B_of_type W hb htyp v) (le_max_left _ _),
      (min_le_left _ _).trans (W.B_le_bMax _)⟩
  · exact ⟨le_rfl, (hb.1 v).2⟩

/-- **Lemma "Refined thresholds", admissibility part.**  If `b_u - δ` is admissible at every
vertex with constant `C₁` and `D_u(X) - δ` is admissible at every vertex `u` of degree `Δ` and
every `X ⊆ N(u)` with constant `C₂`, then `b*_v - δ` is admissible with constant
`max (max C₁ C₂) 0`. -/
lemma bStar_admissible (W : Witness) {C : Type*} [DecidableEq C] {F : SimpleGraph V}
    [DecidableRel F.Adj] {L : V → Finset C} {Δ : ℕ} {b : V → ℝ} {typ : V → Fin 112} {C₁ C₂ : ℝ}
    (h1 : ∀ u, Admissible F L Δ u (b u - deltaG) C₁)
    (h2 : ∀ u, F.degree u = Δ → ∀ X : Finset V, X ⊆ F.neighborFinset u →
      Admissible F L Δ u (subsetThreshold sG F Δ b X - deltaG) C₂) (v : V) :
    Admissible F L Δ v (bStar W F Δ b typ v - deltaG) (max (max C₁ C₂) 0) := by
  have hC1 : C₁ ≤ max (max C₁ C₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ max (max C₁ C₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
  unfold bStar
  split_ifs with hdeg
  · obtain ⟨X₀, hX₀, hsup⟩ := Finset.exists_mem_eq_sup' (s := (F.neighborFinset v).powerset)
      ⟨∅, Finset.empty_mem_powerset _⟩ (fun X => subsetThreshold sG F Δ b X)
    rw [hsup]
    have hX₀sub : X₀ ⊆ F.neighborFinset v := Finset.mem_powerset.mp hX₀
    rcases le_total (subsetThreshold sG F Δ b X₀) (b v) with hle | hle
    · rw [max_eq_left hle]
      exact (h1 v).mono (by linarith [min_le_right (W.B (typ v).castSucc) (b v)]) hC1
    · rw [max_eq_right hle]
      exact (h2 v hdeg X₀ hX₀sub).mono
        (by linarith [min_le_right (W.B (typ v).castSucc) (subsetThreshold sG F Δ b X₀)]) hC2
  · exact (h1 v).mono le_rfl hC1

end Refined

section Assembly

/-- **Theorem A from its components.**  The conclusion of Theorem A follows from
Proposition F(1) (existence of fixed-point thresholds), Proposition F(2) and F(3)
(admissibility), and the hard-core gap `HCGeneral W` for the caps of Section 6. -/
theorem theorem_A_of_components.{u} (W : Witness)
    (hFP : ∀ (V : Type u) [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
      (Δ : ℕ), 1 ≤ Δ → (∀ v, F.degree v ≤ Δ) → FixedPointStatement sG F Δ)
    (hAF : AdmissibleFixedPoint.{u}) (hAS : AdmissibleSubset.{u}) (hHC : HCGeneral.{u} W) :
    TheoremAStatement.{u} := by
  obtain ⟨θ, hθ0, hθ1, Δ₃, hHC'⟩ := hHC
  obtain ⟨ΔF, CF, hAF'⟩ := hAF sG deltaG sG_pos sG_lt_one deltaG_pos
  obtain ⟨ΔS, CS, hAS'⟩ := hAS sG deltaG sG_pos sG_lt_one deltaG_pos
  set K : ℝ := max (max CF CS) 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  set cm : ℝ := 1 / bMax sG with hcm
  set cp : ℝ := 1 / (sG - deltaG) with hcp
  have hbMax_pos : 0 < bMax sG := lt_of_lt_of_le sG_pos (le_bMax sG sG_pos)
  have hcm_pos : 0 < cm := by rw [hcm]; positivity
  have hcmcp : cm ≤ cp := by
    rw [hcm, hcp]
    refine one_div_le_one_div_of_le sG_sub_deltaG_pos ?_
    linarith [le_bMax sG sG_pos, deltaG_pos]
  refine ⟨θ / 20, by positivity,
    max (max Δ₃ (max ΔF ΔS)) (max ⌈ΔstarC sG cm cp θ K⌉₊ 2), ?_⟩
  intro V _ _ _ G _ Δ q hΔ hdeg hq
  have hΔ3 : Δ₃ ≤ Δ := ((le_max_left _ _).trans (le_max_left _ _)).trans hΔ
  have hΔF : ΔF ≤ Δ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hΔ
  have hΔS : ΔS ≤ Δ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hΔ
  have hΔC : ΔstarC sG cm cp θ K ≤ (Δ : ℝ) := by
    have h1 : ⌈ΔstarC sG cm cp θ K⌉₊ ≤ Δ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hΔ
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hΔ2 : 2 ≤ Δ := ((le_max_right _ _).trans (le_max_right _ _)).trans hΔ
  have hΔ1 : 1 ≤ Δ := by omega
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ1
  have hq' : (1 + sG) * (Δ : ℝ) ≤ (q : ℝ) := by
    have : (1 + sG : ℝ) = 2311 / 2000 := by unfold sG; norm_num
    rw [this]; exact hq
  have hq2 : 2 ≤ q := by
    have h2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
    have h3 : (2 : ℝ) ≤ (q : ℝ) := by nlinarith [sG_pos]
    exact_mod_cast h3
  -- the padded graph
  let F := paddedGraph G Δ
  have hdegF : ∀ x : PaddedVertex G Δ, F.degree x ≤ Δ := paddedGraph_degree_le G Δ hdeg hΔ1
  have hpadF : ∀ x : PaddedVertex G Δ, 2 ≤ F.degree x → F.degree x = Δ := by
    intro x hx
    cases x with
    | inl v => exact paddedGraph_degree_orig G Δ v (hdeg v)
    | inr p =>
      rw [paddedGraph_degree_pendant] at hx
      omega
  -- fixed point and types
  obtain ⟨_, _, b, hb, _⟩ := hFP (PaddedVertex G Δ) F Δ hΔ1 hdegF
  have htype : ∀ v : PaddedVertex G Δ, ∃ z : Fin 112,
      W.p z.castSucc ≤ PiMap F Δ b v ∧ PiMap F Δ b v ≤ W.p z.succ := fun v =>
    exists_type W (PiMap_bounds_of_fixedPoint sG_pos hb v).1
      (PiMap_bounds_of_fixedPoint sG_pos hb v).2
  choose typ htyp using htype
  have htyp' : IsTypeAssignment W F Δ b typ := htyp
  -- caps
  set Λ : PaddedVertex G Δ → ℝ := capG W F Δ b typ with hΛdef
  have hbs : ∀ v, sG - deltaG ≤ bStar W F Δ b typ v - deltaG ∧
      bStar W F Δ b typ v - deltaG ≤ bMax sG := by
    intro v
    have h := bStar_bounds W hb htyp' v
    have hsv := (hb.1 v).1
    constructor
    · linarith
    · linarith [deltaG_pos]
  have hΛ : ∀ v, cm / (Δ : ℝ) ≤ Λ v ∧ Λ v ≤ cp / (Δ : ℝ) := by
    intro v
    obtain ⟨h1, h2⟩ := hbs v
    have hpos : 0 < bStar W F Δ b typ v - deltaG := lt_of_lt_of_le sG_sub_deltaG_pos h1
    have hΛv : Λ v = 1 / ((Δ : ℝ) * (bStar W F Δ b typ v - deltaG)) := rfl
    rw [hΛv, hcm, hcp, div_div, div_div]
    have hsd := sG_sub_deltaG_pos
    constructor
    · refine one_div_le_one_div_of_le (mul_pos hΔpos hpos) ?_
      rw [mul_comm (bMax sG)]
      exact mul_le_mul_of_nonneg_left h2 hΔpos.le
    · refine one_div_le_one_div_of_le (mul_pos hsd hΔpos) ?_
      rw [mul_comm (Δ : ℝ)]
      exact mul_le_mul_of_nonneg_right h1 hΔpos.le
  -- condition (HC)
  have hHCF : HCGap F Λ θ := hHC' (PaddedVertex G Δ) F Δ hΔ3 hdegF hpadF b typ hb htyp'
  -- condition (AV)
  have hAVF : AVHyp F (unifList q) Λ Δ K := by
    rw [AVHyp_iff_admissible F (unifList q) Λ Δ (by omega) K]
    intro v
    have hpos : 0 < bStar W F Δ b typ v - deltaG := lt_of_lt_of_le sG_sub_deltaG_pos (hbs v).1
    have hthr : 1 / ((Δ : ℝ) * Λ v) = bStar W F Δ b typ v - deltaG := by
      have hΛv : Λ v = 1 / ((Δ : ℝ) * (bStar W F Δ b typ v - deltaG)) := rfl
      rw [hΛv]; field_simp
    rw [hthr]
    exact bStar_admissible W
      (fun u => hAF' (PaddedVertex G Δ) F Δ q hΔF hdegF hq' b hb u)
      (fun u hu X hX => hAS' (PaddedVertex G Δ) F Δ q hΔS hdegF hq' b hb u hu X hX) v
  -- Theorem C on the padded graph
  have hLF : ∀ v : PaddedVertex G Δ,
      (F.degree v : ℝ) + sG * (Δ : ℝ) ≤ (((unifList q) v).card : ℝ) := by
    intro v
    have hd : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdegF v
    have hc : ((unifList (V := PaddedVertex G Δ) q v).card : ℝ) = (q : ℝ) := by simp [unifList]
    rw [hc]; linarith
  have hgapF : HasUnitRateGap F (unifList q) (θ / 20) :=
    (comparison_theorem F Δ (unifList q) Λ sG cm cp θ K sG_pos hcm_pos hcmcp hθ0 hθ1 hK0 hΔC
      hdegF hLF hΛ hHCF hAVF).2
  -- padding (Lemma C3) and mixing
  have hgapG : HasUnitRateGap G (unifList q) (θ / 20) :=
    (lemma_C3 G Δ q hΔ1 hq2 hdeg).2.2.2 (θ / 20) hgapF
  have hκ : 0 < θ / 20 := by positivity
  refine ⟨hgapG, heatBath_gap hgapG, ?_⟩
  intro ε hε0 hε1 σ₀ hσ₀ t ht
  refine mixing_time_bound hκ hgapG hε0 hε1 hσ₀ ?_
  have hsum : (1 / 2 : ℝ) * ∑ v : V, Real.log (((unifList (V := V) q v).card : ℕ) : ℝ) =
      (Fintype.card V : ℝ) / 2 * Real.log (q : ℝ) := by
    simp [unifList, Finset.card_range]
    ring
  rw [hsum]
  exact ht

end Assembly

end ColoringTriangleFree
