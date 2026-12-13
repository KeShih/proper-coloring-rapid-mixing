import Potts.Counting.Arith

/-! # Log-closeness calculus for the final assembly (COUNT.md §4)

`LogClose t x y` says that `x, y > 0` and `|log x - log y| ≤ t`. The final
estimate is a product of per-part estimates, and the uncolorable tight
components are positive combinations of sub-estimates; log-closeness is
additive under products (`LogClose.mul`, `LogClose.prod`), preserved by
nonnegative combinations with a common tolerance (`LogClose.sum_mul`), and
converts to and from relative errors (`logClose_of_abs_sub_le`,
`abs_sub_le_of_logClose`) and two-sided multiplicative bounds
(`logClose_of_le_div`, `logClose_of_one_sub_mul_le`).
-/

open Finset

namespace Potts.Final

noncomputable section

/-- `x` and `y` are positive and `|log x - log y| ≤ t`. -/
def LogClose (t x y : ℝ) : Prop := 0 < x ∧ 0 < y ∧ |Real.log x - Real.log y| ≤ t

/-- Proof: `log x - log x = 0`. (S) -/
theorem LogClose.refl {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : LogClose t x x := by
  exact ⟨hx, hx, by rw [sub_self, abs_zero]; exact ht⟩

/-- Proof: `abs_sub_comm`. (S) -/
theorem LogClose.symm {t x y : ℝ} (h : LogClose t x y) : LogClose t y x := by
  exact ⟨h.2.1, h.1, by rw [abs_sub_comm]; exact h.2.2⟩

/-- Proof: `le_trans`. (S) -/
theorem LogClose.mono {s t x y : ℝ} (h : LogClose s x y) (hst : s ≤ t) : LogClose t x y := by
  exact ⟨h.1, h.2.1, h.2.2.trans hst⟩

/-- Proof: triangle inequality `abs_sub_le`. (S) -/
theorem LogClose.trans {s t x y z : ℝ} (h1 : LogClose s x y) (h2 : LogClose t y z) :
    LogClose (s + t) x z := by
  exact ⟨h1.1, h2.2.1, (abs_sub_le _ _ _).trans (add_le_add h1.2.2 h2.2.2)⟩

/-- Proof: `Real.log_mul` on both sides, then `abs_add`. (S) -/
theorem LogClose.mul {s t x y x' y' : ℝ} (h : LogClose s x y) (h' : LogClose t x' y') :
    LogClose (s + t) (x * x') (y * y') := by
  refine ⟨mul_pos h.1 h'.1, mul_pos h.2.1 h'.2.1, ?_⟩
  rw [Real.log_mul h.1.ne' h'.1.ne', Real.log_mul h.2.1.ne' h'.2.1.ne']
  calc |Real.log x + Real.log x' - (Real.log y + Real.log y')|
      = |(Real.log x - Real.log y) + (Real.log x' - Real.log y')| := by ring_nf
    _ ≤ |Real.log x - Real.log y| + |Real.log x' - Real.log y'| := abs_add_le _ _
    _ ≤ s + t := add_le_add h.2.2 h'.2.2

/-- Proof: `Finset.induction_on S`, `LogClose.refl` (tolerance `0`) for the empty
product and `LogClose.mul` for the step. (S) -/
theorem LogClose.prod {ι : Type*} (S : Finset ι) {t x y : ι → ℝ}
    (h : ∀ i ∈ S, LogClose (t i) (x i) (y i)) :
    LogClose (∑ i ∈ S, t i) (∏ i ∈ S, x i) (∏ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using LogClose.refl (x := 1) one_pos le_rfl
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a S)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A nonnegative combination of `t`-close pairs is `t`-close.
Proof: `LogClose t x y ↔ exp(-t) y ≤ x ≤ exp t y` (via `Real.log_le_log_iff`,
`Real.exp_log`); multiply by `w i ≥ 0` and sum; the sums are positive since
`0 < Σ w y` and each `x i ≥ exp(-t) y i`. (S) -/
theorem LogClose.sum_mul {ι : Type*} (S : Finset ι) {t : ℝ} {w x y : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (h : ∀ i ∈ S, LogClose t (x i) (y i))
    (hpos : 0 < ∑ i ∈ S, w i * y i) :
    LogClose t (∑ i ∈ S, w i * x i) (∑ i ∈ S, w i * y i) := by
  -- `LogClose t a b` iff `a ≤ e^t b` and `b ≤ e^t a`
  have key : ∀ a b : ℝ, 0 < a → 0 < b → |Real.log a - Real.log b| ≤ t →
      a ≤ Real.exp t * b := by
    intro a b ha hb hab
    have h1 : Real.log a ≤ t + Real.log b := by linarith [(abs_le.1 hab).2]
    calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
      _ ≤ Real.exp (t + Real.log b) := Real.exp_le_exp.2 h1
      _ = Real.exp t * b := by rw [Real.exp_add, Real.exp_log hb]
  have hxy : ∑ i ∈ S, w i * x i ≤ Real.exp t * ∑ i ∈ S, w i * y i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := key _ _ (h i hi).1 (h i hi).2.1 (h i hi).2.2
    nlinarith [hw i hi]
  have hyx : ∑ i ∈ S, w i * y i ≤ Real.exp t * ∑ i ∈ S, w i * x i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := key _ _ (h i hi).2.1 (h i hi).1 (by rw [abs_sub_comm]; exact (h i hi).2.2)
    nlinarith [hw i hi]
  have hX : 0 < ∑ i ∈ S, w i * x i := by
    by_contra hc
    push Not at hc
    have : Real.exp t * ∑ i ∈ S, w i * x i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le hc
    linarith
  refine ⟨hX, hpos, abs_le.2 ⟨?_, ?_⟩⟩
  · have := Real.log_le_log hpos hyx
    rw [Real.log_mul (Real.exp_pos t).ne' hX.ne', Real.log_exp] at this
    linarith
  · have := Real.log_le_log hX hxy
    rw [Real.log_mul (Real.exp_pos t).ne' hpos.ne', Real.log_exp] at this
    linarith

/-- Relative error `ε ≤ 1/2` gives log error `2ε`.
Proof: `(1-ε) y ≤ x ≤ (1+ε) y`; `log (1+ε) ≤ ε` (`Real.log_le_sub_one_of_pos`) and
`-log (1-ε) ≤ 2ε` (`Counting.neg_log_one_sub_le`). (S) -/
theorem logClose_of_abs_sub_le {ε x y : ℝ} (hy : 0 < y) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (h : |x - y| ≤ ε * y) : LogClose (2 * ε) x y := by
  have hab := abs_le.1 h
  have hy1 : 0 < (1 - ε) * y := mul_pos (by linarith) hy
  have hx : 0 < x := by nlinarith
  refine ⟨hx, hy, abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 : Real.log ((1 - ε) * y) ≤ Real.log x := Real.log_le_log hy1 (by nlinarith)
    rw [Real.log_mul (by linarith) hy.ne'] at h1
    have h2 := Counting.neg_log_one_sub_le hε hε1
    linarith
  · have h1 : Real.log x ≤ Real.log ((1 + ε) * y) := Real.log_le_log hx (by nlinarith)
    rw [Real.log_mul (by linarith) hy.ne'] at h1
    have h2 : Real.log (1 + ε) ≤ ε := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by linarith)
      linarith
    linarith

/-- `a ≤ b ≤ a / (1 - θ)` with `θ ≤ 1/2` gives `LogClose (2θ) b a`.
Proof: `Counting.log_le_of_le_div_one_sub`. (S) -/
theorem logClose_of_le_div {θ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ a / (1 - θ))
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) : LogClose (2 * θ) b a := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨h1, h2⟩ := Counting.log_le_of_le_div_one_sub ha hab hb hθ hθ1
  exact ⟨hb0, ha, abs_le.2 ⟨by linarith, h2⟩⟩

/-- `(1 - θ) b ≤ a ≤ b` with `θ ≤ 1/2` gives `LogClose (2θ) a b`.
Proof: `Counting.log_le_of_one_sub_mul_le`. (S) -/
theorem logClose_of_one_sub_mul_le {θ a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : (1 - θ) * b ≤ a) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) : LogClose (2 * θ) a b := by
  obtain ⟨h1, h2⟩ := Counting.log_le_of_one_sub_mul_le ha hab hb hθ hθ1
  refine ⟨ha, lt_of_lt_of_le ha hab, ?_⟩
  rw [abs_sub_comm]
  exact abs_le.2 ⟨by linarith, h2⟩

/-- Back to relative error: `LogClose t x y` with `t ≤ 1` gives `|x - y| ≤ 2 t y`.
Proof: `x = y · exp s` with `s = log x - log y`, `|s| ≤ t ≤ 1`, and
`Real.abs_exp_sub_one_le`. (S) -/
theorem abs_sub_le_of_logClose {t x y : ℝ} (h : LogClose t x y) (ht : t ≤ 1) :
    |x - y| ≤ 2 * t * y := by
  obtain ⟨hx, hy, hs⟩ := h
  have hxe : x - y = y * (Real.exp (Real.log x - Real.log y) - 1) := by
    rw [Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
    field_simp
  have hs1 : |Real.log x - Real.log y| ≤ 1 := hs.trans ht
  have he := Real.abs_exp_sub_one_le hs1
  rw [hxe, abs_mul, abs_of_pos hy]
  nlinarith [abs_nonneg (Real.exp (Real.log x - Real.log y) - 1)]

end

end Potts.Final
