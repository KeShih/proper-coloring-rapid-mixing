import Endpoint.Statement
import Endpoint.LargePalette

/-! # From normalized tests to uniform mixing

For `q ≤ 2n`, one power of `n + 1` pays for random-site updates and two
more absorb the logarithm of the number of proper colourings.
-/

open ColoringFiveQuarters

namespace Endpoint

universe u

noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

private lemma scaleInner {α : Type*} (S : Finset α) (a : ℝ) (f g : α → ℝ) :
    finInner S (fun x => a * f x) (fun x => a * g x) = a ^ 2 * finInner S f g := by
  unfold finInner
  rw [← finE_smul]
  exact finE_congr S fun x _ => by ring

/-- A bound on centered tests of norm one gives the same unit-rate gap.
For zero variance the conclusion follows directly from positivity of the energy. -/
theorem testBound.unitRateGap {b : ℝ} (h : testBound G q b) :
    HasUnitRateGap G (unifList q) b := by
  intro f
  let S := Ω G (unifList q)
  rcases (finVar_nonneg S f).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]
    exact finInner_Lop_nonneg _ _ _
  have hS : S.Nonempty := by
    by_contra hempty
    simp [Finset.not_nonempty_iff_eq_empty.mp hempty, finVar, finNormSq, finInner, finE] at hpos
  let g := fun x => f x - finE S f
  let a := (Real.sqrt (finVar S f))⁻¹
  have ha : a ^ 2 = (finVar S f)⁻¹ := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hpos.le]
  have hmean : finE S (fun x => a * g x) = 0 := by
    unfold g
    rw [finE_smul, finE_sub, finE_const S hS, sub_self, mul_zero]
  have hnorm : finNormSq S (fun x => a * g x) = 1 := by
    rw [finNormSq, scaleInner, ha]
    exact inv_mul_cancel₀ hpos.ne'
  have henergy :
      finInner S g (Lop G (unifList q) g) = finInner S f (Lop G (unifList q) f) := by
    unfold S
    rw [finInner_Lop_eq_sum_normSq, finInner_Lop_eq_sum_normSq]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hQ : ∀ x ∈ S, Qv G (unifList q) v g x = Qv G (unifList q) v f x :=
      fun _ hx => Qv_sub_const hx v f (finE S f)
    exact finInner_congr S hQ hQ
  have hscale : Lop G (unifList q) (fun x => a * g x) =
      fun x => a * Lop G (unifList q) g x := funext (Lop_smul _ _ _ _)
  have ht := h _ hmean hnorm
  rw [hscale, scaleInner, ha, henergy, ← div_eq_inv_mul] at ht
  exact (le_div_iff₀ hpos).mp ht

/-- Conversely, restrict a unit-rate gap to centered tests of norm one. -/
theorem gap_testBound {b : ℝ} (h : HasUnitRateGap G (unifList q) b) :
    testBound G q b := by
  intro f hmean hnorm
  simpa only [finVar, hmean, sub_zero, hnorm, mul_one] using h f

private lemma logCost {n k ε : ℝ} (hn : 0 ≤ n) (hk : 0 < k) (hle : k ≤ 2 * n)
    (he : 0 < ε) (he' : ε < 1) :
    n / 2 * Real.log k + Real.log (1 / (2 * ε)) ≤
      (n + 1) ^ 2 * (1 + Real.log (1 / ε)) := by
  have hlog := Real.log_nonneg ((one_le_div he).mpr he'.le)
  have hlogk : Real.log k ≤ 2 * n := by linarith [Real.log_le_sub_one_of_pos hk]
  have hloge : Real.log (1 / (2 * ε)) ≤ Real.log (1 / ε) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le he (by linarith))
  calc
    _ ≤ n / 2 * (2 * n) + Real.log (1 / ε) :=
      add_le_add (mul_le_mul_of_nonneg_left hlogk (by positivity)) hloge
    _ ≤ _ := by
      rw [mul_add, mul_one]
      exact add_le_add (by nlinarith) (le_mul_of_one_le_left hlog (by nlinarith))

/-- For at most twice as many colours as vertices, an inverse-polynomial
test bound yields relaxation and worst-start mixing with exponent `C + 3`. -/
theorem guarantee_of_testBound [Nonempty V] {C : ℕ} (hq : 0 < q)
    (hsmall : q ≤ 2 * Fintype.card V)
    (h : testBound G q (1 / (((Fintype.card V : ℝ) + 1) ^ C))) :
    guarantee G q (((Fintype.card V : ℝ) + 1) ^ (C + 3)) := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hfac : (n + 1) ^ C * n ≤ (n + 1) ^ (C + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hgap := heatBath_gap h.unitRateGap
  refine ⟨heatBath_isRevPSD, fun f => le_trans ?_ (hgap f), ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (finVar_nonneg _ _)
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact hfac.trans (pow_le_pow_right₀ (by linarith) (by omega))
  · intro ε he he' x hx t ht
    refine qColoring_mixing_of_gap (by positivity) he heatBath_isRevPSD hgap hx (le_trans ?_ ht)
    have hlog := Real.log_nonneg ((one_le_div he).mpr he'.le)
    have hsmall' : (q : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast hsmall
    have hcost := logCost hn.le (Nat.cast_pos.mpr hq) hsmall' he he'
    rw [div_div_eq_mul_div, div_one, mul_comm (Fintype.card V : ℝ),
      pow_add (n + 1) (C + 1) 2, mul_assoc ((n + 1) ^ (C + 1))]
    exact (mul_le_mul_of_nonneg_left hcost (by positivity)).trans
      (mul_le_mul_of_nonneg_right hfac (by positivity))

/-- It suffices to bound normalized tests uniformly for the palettes up to `2n`. -/
theorem statement_of_testBound
    (h : ∃ C : ℕ,
      ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
        (F : SimpleGraph W) [DecidableRel F.Adj] (k : ℕ),
        (∀ v, F.degree v + 2 ≤ k) → k ≤ 2 * Fintype.card W →
        testBound F k (1 / (((Fintype.card W : ℝ) + 1) ^ C))) :
    Statement.{u} := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 3, by omega, ?_⟩
  intro W _ _ _ F _ k hdeg
  rcases le_or_gt k (2 * Fintype.card W) with hsmall | hlarge
  · obtain ⟨v⟩ := ‹Nonempty W›
    have hk : 0 < k := lt_of_lt_of_le (by omega) (hdeg v)
    exact guarantee_of_testBound hk hsmall (hC W F k hdeg hsmall)
  · apply (largePalette F k hlarge).mono (by positivity)
    apply pow_le_pow_right₀ _ (by omega)
    exact le_add_of_nonneg_left (by positivity)

end

end Endpoint
