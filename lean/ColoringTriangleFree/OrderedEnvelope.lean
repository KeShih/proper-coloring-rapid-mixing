import ColoringTriangleFree.OrderedWitness

/-!
# Section 6 (general graphs): the envelope bound and the functions `J_{l,z,j}`

* `occEfun_le_five`, `occE_le_five`: `E_{A,K,τ}(w) ≤ 8 e^{-1/2} < 5` for `A ≥ 1/2`, `0 ≤ K ≤ 2`
  (display `eq:E-bound`).
* `Jfun_nonneg`, `Jfun_le_five`, `Jfun_mono`, `le_Jfun`: `J_{l,z,j}` is nondecreasing on
  `(-∞, 1]` with values in `[0, 5]`, and dominates the summand of the contraction inequality.
* `avg_le_integral`: the average of a nondecreasing function over the points
  `1 - t̄ - (1+n)/Δ`, `0 ≤ n ≤ m`, is at most `∫₀¹ J(1 - t̄ - u m/Δ) du`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.OC

/-! ### The envelope bound -/

lemma exp_neg_half_lt : Real.exp (-(1 / 2 : ℝ)) < 5 / 8 := by
  rw [Real.exp_neg]
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h2 : (8 / 5 : ℝ) < Real.exp (1 / 2) := by
    refine lt_of_lt_of_le ?_ h
    norm_num
  have hpos := Real.exp_pos (1 / 2 : ℝ)
  rw [inv_lt_comm₀ hpos (by norm_num)]
  refine lt_of_le_of_lt ?_ h2
  norm_num

/-- Display `eq:E-bound`: `w e^{1-t} (1 + K t - A w)₊ ≤ 8 e^{-1/2} < 5` for `A ≥ 1/2`,
`0 ≤ K ≤ 2`. -/
theorem occEfun_le_five {A K w t : ℝ} (hA : 1 / 2 ≤ A) (hK0 : 0 ≤ K) (hK : K ≤ 2) (hw : 0 ≤ w)
    (ht : 0 ≤ t) : occEfun A K w t ≤ 5 := by
  unfold occEfun
  rcases le_or_gt (1 + K * t - A * w) 0 with hneg | hpos
  · rw [max_eq_right hneg, mul_zero]; norm_num
  · rw [max_eq_left hpos.le]
    have h1 : w * (1 + K * t - A * w) ≤ (1 + 2 * t) ^ 2 / 2 := by
      have hKt : K * t ≤ 2 * t := mul_le_mul_of_nonneg_right hK ht
      have hAw : w / 2 ≤ A * w := by nlinarith
      have h2 : w * (1 + K * t - A * w) ≤ w * (1 + 2 * t - w / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hw
      nlinarith [sq_nonneg (w - (1 + 2 * t))]
    have hu0 : 0 ≤ (1 + 2 * t) / 4 := by positivity
    have h2 : (1 + 2 * t) / 4 ≤ Real.exp ((1 + 2 * t) / 4 - 1) := by
      linarith [Real.add_one_le_exp ((1 + 2 * t) / 4 - 1)]
    have h3 : ((1 + 2 * t) / 4) ^ 2 ≤ Real.exp (t - 3 / 2) := by
      have h4 : ((1 + 2 * t) / 4) ^ 2 ≤ Real.exp ((1 + 2 * t) / 4 - 1) ^ 2 :=
        pow_le_pow_left₀ hu0 h2 2
      have h5 : Real.exp ((1 + 2 * t) / 4 - 1) ^ 2 = Real.exp (t - 3 / 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      linarith
    have h6 : Real.exp (1 - t) * Real.exp (t - 3 / 2) = Real.exp (-(1 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h7 := exp_neg_half_lt
    have hpos' := Real.exp_pos (1 - t)
    calc w * Real.exp (1 - t) * (1 + K * t - A * w)
        = Real.exp (1 - t) * (w * (1 + K * t - A * w)) := by ring
      _ ≤ Real.exp (1 - t) * ((1 + 2 * t) ^ 2 / 2) := mul_le_mul_of_nonneg_left h1 hpos'.le
      _ = 8 * (Real.exp (1 - t) * ((1 + 2 * t) / 4) ^ 2) := by ring
      _ ≤ 8 * (Real.exp (1 - t) * Real.exp (t - 3 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hpos'.le) (by norm_num)
      _ = 8 * Real.exp (-(1 / 2)) := by rw [h6]
      _ ≤ 5 := by linarith

/-- **Envelope bound** (display `eq:E-bound`): `E_{A,K,τ}(w) ≤ 5` for `A ≥ 1/2`, `0 ≤ K ≤ 2`. -/
theorem occE_le_five {A K w : ℝ} (hA : 1 / 2 ≤ A) (hK0 : 0 ≤ K) (hK : K ≤ 2) (hw : 0 ≤ w)
    (T : ℝ≥0∞) : occE A K T w ≤ 5 :=
  occE_le fun _ ht _ => occEfun_le_five hA hK0 hK hw ht

lemma occE_nonneg {A K w : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hw : 0 ≤ w) (T : ℝ≥0∞) :
    0 ≤ occE A K T w :=
  (occEfun_nonneg (A := A) (K := K) (t := 0) hw).trans (le_occE hA hK hw le_rfl (by simp))

/-! ### Slopes and the contraction rate -/

lemma slopeK_ge {ξ : ℝ} (h : 0 ≤ ξ) : 1 / 2 ≤ slopeK ξ := by unfold slopeK; linarith
lemma slopeK_le {ξ : ℝ} (h : ξ ≤ 1) : slopeK ξ ≤ 249 / 200 := by unfold slopeK; linarith
lemma slopeK_pos {ξ : ℝ} (h : 0 ≤ ξ) : 0 < slopeK ξ := by have := slopeK_ge h; linarith

lemma e0G_lt_exp : e0G < Real.exp 1 := by
  unfold e0G
  have := Real.exp_one_gt_d9
  linarith

lemma rhoG_pos : 0 < rhoG := by
  unfold rhoG
  exact Real.sqrt_pos.mpr (div_pos e0G_pos (Real.exp_pos 1))

lemma rhoG_lt_one : rhoG < 1 := by
  unfold rhoG
  have h1 : e0G / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]; exact e0G_lt_exp
  have h2 := Real.sqrt_lt_sqrt (div_nonneg e0G_pos.le (Real.exp_pos 1).le) h1
  rwa [Real.sqrt_one] at h2

lemma rhoG_sq : rhoG ^ 2 = e0G / Real.exp 1 := by
  unfold rhoG
  exact Real.sq_sqrt (div_nonneg e0G_pos.le (Real.exp_pos 1).le)

lemma exp_mul_rhoG_sq : Real.exp 1 * rhoG ^ 2 = e0G := by
  rw [rhoG_sq]
  field_simp

/-! ### The functions `J_{l,z,j}` -/

section Jfun

variable (W : Witness) (l : Fin 720) (z j : Fin 112)

/-- The set whose supremum is `J_{l,z,j}(ξ)`. -/
def Jset (ξ : ℝ) : Set ℝ :=
  {val : ℝ | ∃ ξ' x β β' : ℝ, 0 ≤ ξ' ∧ ξ' ≤ ξ ∧
    (l : ℝ) / 720 ≤ x ∧ x ≤ ((l : ℝ) + 1) / 720 ∧
    W.B z.succ - deltaG ≤ β ∧ β ≤ W.B z.castSucc - deltaG ∧
    W.B j.succ - deltaG ≤ β' ∧ β' ≤ W.B j.castSucc - deltaG ∧
    val = W.h j ξ' * occE (slopeK x) (slopeK ξ') (ENNReal.ofReal (ξ' / (sG - deltaG)))
      (rhoG * Real.sqrt (W.h z x * β / (W.h j ξ' * β')))}

lemma Jfun_eq (ξ : ℝ) : W.Jfun l z j ξ = sSup (Jset W l z j ξ) := rfl

lemma Jset_bound {ξ : ℝ} (hξ : ξ ≤ 1) {val : ℝ} (h : val ∈ Jset W l z j ξ) :
    0 ≤ val ∧ val ≤ 5 := by
  obtain ⟨ξ', x, β, β', h0, h1, hx0, hx1, _, _, _, _, rfl⟩ := h
  have hl0 : (0 : ℝ) ≤ (l : ℝ) / 720 := by positivity
  have hx : 0 ≤ x := hl0.trans hx0
  have hξ' : ξ' ≤ 1 := h1.trans hξ
  have hA := slopeK_ge hx
  have hK0 := (slopeK_pos h0).le
  have hK := slopeK_le hξ'
  have hw : 0 ≤ rhoG * Real.sqrt (W.h z x * β / (W.h j ξ' * β')) :=
    mul_nonneg rhoG_pos.le (Real.sqrt_nonneg _)
  have hh0 : 0 ≤ W.h j ξ' := by
    have := W.h_lower j ξ' ⟨h0, hξ'⟩
    linarith
  have hh1 : W.h j ξ' ≤ 1 := W.h_upper j ξ' ⟨h0, hξ'⟩
  have hE0 := occE_nonneg (by linarith : (0 : ℝ) ≤ slopeK x) hK0 hw
    (ENNReal.ofReal (ξ' / (sG - deltaG)))
  have hE5 := occE_le_five (by linarith : (1 / 2 : ℝ) ≤ slopeK x) hK0 (by linarith) hw
    (ENNReal.ofReal (ξ' / (sG - deltaG)))
  refine ⟨mul_nonneg hh0 hE0, ?_⟩
  calc W.h j ξ' * occE (slopeK x) (slopeK ξ') (ENNReal.ofReal (ξ' / (sG - deltaG)))
        (rhoG * Real.sqrt (W.h z x * β / (W.h j ξ' * β')))
      ≤ 1 * 5 := mul_le_mul hh1 hE5 hE0 zero_le_one
    _ = 5 := one_mul 5

lemma Jset_bddAbove {ξ : ℝ} (hξ : ξ ≤ 1) : BddAbove (Jset W l z j ξ) :=
  ⟨5, fun _ h => (Jset_bound W l z j hξ h).2⟩

lemma Jfun_nonneg {ξ : ℝ} (hξ : ξ ≤ 1) : 0 ≤ W.Jfun l z j ξ := by
  rw [Jfun_eq]
  exact Real.sSup_nonneg fun _ h => (Jset_bound W l z j hξ h).1

/-- `J_{l,z,j} ≤ 5` on `(-∞, 1]`. -/
lemma Jfun_le_five {ξ : ℝ} (hξ : ξ ≤ 1) : W.Jfun l z j ξ ≤ 5 := by
  rw [Jfun_eq]
  exact Real.sSup_le (fun _ h => (Jset_bound W l z j hξ h).2) (by norm_num)

/-- `J_{l,z,j}` is nondecreasing on `(-∞, 1]`. -/
lemma Jfun_mono {ξ₁ ξ₂ : ℝ} (h : ξ₁ ≤ ξ₂) (h2 : ξ₂ ≤ 1) :
    W.Jfun l z j ξ₁ ≤ W.Jfun l z j ξ₂ := by
  have hnn := Jfun_nonneg W l z j h2
  rw [Jfun_eq] at hnn ⊢
  rw [Jfun_eq]
  refine Real.sSup_le (fun val hval => le_csSup (Jset_bddAbove W l z j h2) ?_) hnn
  obtain ⟨ξ', x, β, β', h0, h1, hrest⟩ := hval
  exact ⟨ξ', x, β, β', h0, h1.trans h, hrest⟩

/-- The summand of the contraction inequality is at most `J_{l,z,j}(ξ)`. -/
lemma le_Jfun {ξ x β β' : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hx0 : (l : ℝ) / 720 ≤ x) (hx1 : x ≤ ((l : ℝ) + 1) / 720)
    (hβ0 : W.B z.succ - deltaG ≤ β) (hβ1 : β ≤ W.B z.castSucc - deltaG)
    (hβ'0 : W.B j.succ - deltaG ≤ β') (hβ'1 : β' ≤ W.B j.castSucc - deltaG) :
    W.h j ξ * occE (slopeK x) (slopeK ξ) (ENNReal.ofReal (ξ / (sG - deltaG)))
      (rhoG * Real.sqrt (W.h z x * β) / Real.sqrt (W.h j ξ * β')) ≤ W.Jfun l z j ξ := by
  have hβ'pos : 0 < β' := by
    have := B_ge W j.succ
    have := sG_sub_delta_pos
    linarith
  have hh0 : 0 ≤ W.h j ξ := by
    have := W.h_lower j ξ ⟨hξ0, hξ1⟩
    linarith
  have e : rhoG * Real.sqrt (W.h z x * β) / Real.sqrt (W.h j ξ * β') =
      rhoG * Real.sqrt (W.h z x * β / (W.h j ξ * β')) := by
    rw [Real.sqrt_div' _ (mul_nonneg hh0 hβ'pos.le), mul_div_assoc]
  rw [e, Jfun_eq]
  exact le_csSup (Jset_bddAbove W l z j hξ1)
    ⟨ξ, x, β, β', hξ0, le_rfl, hx0, hx1, hβ0, hβ1, hβ'0, hβ'1, rfl⟩

end Jfun

/-! ### Discrete averages and integrals -/

/-- The average of `g 0, …, g m`. -/
noncomputable def avgF (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (m + 1), g n) / ((m : ℝ) + 1)

/-- The average of a function `J` that is nondecreasing on `(-∞, 1]` over the points
`1 - t̄ - (1 + n)/Δ`, `0 ≤ n ≤ m`, is at most `∫₀¹ J(1 - t̄ - u m/Δ) du`. -/
theorem avg_le_integral (J : ℝ → ℝ) (hJ : ∀ a b : ℝ, a ≤ b → b ≤ 1 → J a ≤ J b)
    {tb : ℝ} (htb : 0 ≤ tb) {D : ℝ} (hD : 0 < D) (m : ℕ) :
    avgF (fun n => J (1 - tb - (1 + (n : ℝ)) / D)) m ≤
      ∫ u in (0 : ℝ)..1, J (1 - tb - u * ((m : ℝ) / D)) := by
  have hc : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmD : (0 : ℝ) ≤ (m : ℝ) / D := by positivity
  have hanti : AntitoneOn (fun y : ℝ => J (1 - tb - (y / ((m : ℝ) + 1)) * ((m : ℝ) / D)))
      (Set.Icc 0 (0 + ((m + 1 : ℕ) : ℝ))) := by
    intro y1 hy1 y2 hy2 h12
    refine hJ _ _ ?_ ?_
    · have h1 : y1 / ((m : ℝ) + 1) ≤ y2 / ((m : ℝ) + 1) := div_le_div_of_nonneg_right h12 hc.le
      have h2 := mul_le_mul_of_nonneg_right h1 hmD
      linarith
    · have h1 : 0 ≤ y1 / ((m : ℝ) + 1) := div_nonneg hy1.1 hc.le
      have h2 := mul_nonneg h1 hmD
      linarith
  have h1 := AntitoneOn.sum_le_integral hanti
  have h2 : ∫ y in (0 : ℝ)..0 + ((m + 1 : ℕ) : ℝ),
      J (1 - tb - (y / ((m : ℝ) + 1)) * ((m : ℝ) / D)) =
      ((m : ℝ) + 1) * ∫ u in (0 : ℝ)..1, J (1 - tb - u * ((m : ℝ) / D)) := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := (m : ℝ) + 1)
      (fun u => J (1 - tb - u * ((m : ℝ) / D))) hc.ne'
    simp only [zero_div, div_self hc.ne', smul_eq_mul] at h
    rw [← h]
    congr 1
    push_cast
    ring
  have h3 : ∑ n ∈ Finset.range (m + 1), J (1 - tb - (1 + (n : ℝ)) / D) ≤
      ∑ i ∈ Finset.range (m + 1),
        J (1 - tb - ((0 + ((i + 1 : ℕ) : ℝ)) / ((m : ℝ) + 1)) * ((m : ℝ) / D)) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have e : (0 + ((n + 1 : ℕ) : ℝ)) / ((m : ℝ) + 1) * ((m : ℝ) / D) =
        ((1 + (n : ℝ)) / D) * ((m : ℝ) / ((m : ℝ) + 1)) := by
      push_cast
      field_simp
      ring
    have hmc : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hc]; linarith
    have hmc0 : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
    have hn0 : 0 ≤ (1 + (n : ℝ)) / D := by positivity
    refine hJ _ _ ?_ ?_
    · rw [e]
      have := mul_le_mul_of_nonneg_left hmc hn0
      linarith
    · rw [e]
      have := mul_nonneg hn0 hmc0
      linarith
  unfold avgF
  rw [div_le_iff₀ hc]
  rw [h2] at h1
  linarith

end ColoringTriangleFree.OC
