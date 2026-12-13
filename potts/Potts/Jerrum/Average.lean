import Potts.Jerrum.Reversible

/-! # Random-site averages and mixing times for weighted reversible chains

* `siteAvg P = (1/n) Σ_i P_i` inherits reversibility and nonnegative spectrum from
  the site kernels `P_i`.
* `wTV_le_eps_of_gap`: a gap `γ > 0` gives `d_TV(t) ≤ ε` from every start once
  `t ≥ (1/γ) (½ log(1/μ_min) + log(1/(2ε)))`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Jerrum

noncomputable section

section Average

variable {α ι : Type*} [DecidableEq α] [Fintype ι] {X : Finset α} {π : α → ℝ}

/-- Random-site average `(1/n) Σ_i P_i` of site kernels. -/
def siteAvg (P : ι → α → α → ℝ) (x y : α) : ℝ :=
  (∑ i, P i x y) / (Fintype.card ι : ℝ)

theorem markovApply_siteAvg (P : ι → α → α → ℝ) (f : α → ℝ) (x : α) :
    markovApply X (siteAvg P) f x = (∑ i, markovApply X (P i) f x) / (Fintype.card ι : ℝ) := by
  unfold markovApply siteAvg
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem isWRevPSD_siteAvg [Nonempty ι] {P : ι → α → α → ℝ}
    (hP : ∀ i, IsWRevPSD X π (P i)) : IsWRevPSD X π (siteAvg P) where
  nonneg x hx y hy :=
    div_nonneg (Finset.sum_nonneg fun i _ => (hP i).nonneg x hx y hy) (Nat.cast_nonneg _)
  row_sum x hx := by
    unfold siteAvg
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [(hP _).row_sum x hx]
    simp
  rev x hx y hy := by
    unfold siteAvg
    rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hP i).rev x hx y hy
  psd f := by
    simp_rw [markovApply_siteAvg]
    have h : ∑ x ∈ X, π x * f x * ((∑ i, markovApply X (P i) f x) / (Fintype.card ι : ℝ)) =
        (∑ i, ∑ x ∈ X, π x * f x * markovApply X (P i) f x) / (Fintype.card ι : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_div_assoc', Finset.mul_sum]
    rw [h]
    exact div_nonneg (Finset.sum_nonneg fun i _ => (hP i).psd f) (Nat.cast_nonneg _)

end Average

section Mixing

variable {α : Type*} [DecidableEq α] {X : Finset α} {π : α → ℝ} {P : α → α → ℝ}

/-- **Mixing time from the gap.** If `γ > 0` is a gap and `μ_min ≤ π(x₀)/Z`, then
`d_TV(P^t(x₀, ·), π/Z) ≤ ε` once `t ≥ (1/γ) (½ log(1/μ_min) + log(1/(2ε)))`. -/
theorem wTV_le_eps_of_gap (hπ : ∀ x ∈ X, 0 < π x) (hP : IsWRevPSD X π P) {γ : ℝ}
    (hgap : HasWGap X π P γ) (hγ : 0 < γ) {x₀ : α} (hx₀ : x₀ ∈ X) {μmin : ℝ}
    (hμ0 : 0 < μmin) (hμ : μmin ≤ π x₀ / ∑ z ∈ X, π z) {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : (1 / γ) * ((1 / 2 : ℝ) * Real.log (1 / μmin) + Real.log (1 / (2 * ε))) ≤ t) :
    wTV X π (markovPow X P t x₀) ≤ ε := by
  refine (wTV_le_of_gap_min hπ hP hgap hx₀ hμ0 hμ t).trans ?_
  set L := Real.log (1 / μmin)
  have hexpL : Real.exp L = 1 / μmin := Real.exp_log (by positivity)
  have hsqrt : Real.sqrt (1 / μmin - 1) ≤ Real.exp (L / 2) := by
    rw [Real.exp_half, hexpL]
    exact Real.sqrt_le_sqrt (by linarith)
  have hγt : L / 2 + Real.log (1 / (2 * ε)) ≤ γ * t := by
    have h := mul_le_mul_of_nonneg_left ht hγ.le
    rw [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul] at h
    linarith
  have hexp : Real.exp (L / 2) * Real.exp (-γ * t) ≤ 2 * ε := by
    rw [← Real.exp_add]
    calc Real.exp (L / 2 + -γ * t) ≤ Real.exp (-Real.log (1 / (2 * ε))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 * ε := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  calc (1 / 2 : ℝ) * Real.sqrt (1 / μmin - 1) * Real.exp (-γ * t)
      ≤ (1 / 2 : ℝ) * Real.exp (L / 2) * Real.exp (-γ * t) := by
        gcongr
    _ = (1 / 2 : ℝ) * (Real.exp (L / 2) * Real.exp (-γ * t)) := by ring
    _ ≤ (1 / 2 : ℝ) * (2 * ε) := by gcongr
    _ = ε := by ring

end Mixing

end

end Potts.Jerrum
