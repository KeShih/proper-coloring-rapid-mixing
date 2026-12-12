import Endpoint.ScoreCost
import Endpoint.JointReportParent

/-! # Weighted score bound for the joint report parent -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.JointReport.Draw
open ReportLaw Thinning Erasure

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : V → Option C) (r : Finset V)

/-- The deterministic raw mass and multiplier bounds and the second
moment of the product on the regular region. -/
structure Bounds (Z : W → ℝ) (n : ℕ) (regular : Bool) (B L T : ℝ) : Prop where
  full : ∀ w, ∑ y, D.M x w y ≤ L
  product : ∀ w j, j < n → Masks.total (D.U x r w) j * (∑ y, D.M x w y) *
    Masks.multiplier (D.U x r w) (Z w) j ^ 2 ≤ B
  residual : regular → L * Masks.avg D.μ (fun w =>
    Masks.remainder (Masks.total (D.U x r w)) (Z w) n ^ 2) ≤ T * u s ρ x r base

private lemma normalized_correction {Y : Type*} [Fintype Y] [DecidableEq Y] (m K g : Y → ℝ)
    (b : Y) {A : ℝ} (hA : 0 < A) :
    Masks.correction (fun y => m y / A) K g b = Masks.correction m K g b := by
  have h (f : Y → ℝ) : Masks.avg (fun y => m y / A) f = Masks.avg m f / A := by
    simp only [Masks.avg, sum_div, div_mul_eq_mul_div]
  funext y
  unfold Masks.correction
  rw [h, h, ← sub_div, div_div_div_cancel_right₀ hA.ne']

lemma H_cost (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card < Fintype.card C)
    (g : Index V C → ℝ) (Z : W → ℝ) (n : ℕ) (regular : Bool)
    {B L T A : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hA : 0 < A)
    (hb : D.Bounds x r Z n regular B L T) :
    let p := fun y => mass s x y / A
    Masks.avg p (fun y => D.H x r g Z n p regular y ^ 2 / ratio x r s ρ y) ≤
      2 * ((n : ℝ) ^ 2 * B + T) * Masks.avg p (fun y => g y ^ 2) := by
  dsimp only
  apply Masks.normalize_cost _ _ _ _ hA.le
  have hm (y : Index V C) : 0 ≤ mass s x y := by
    obtain ⟨lo,hi⟩ := restricted_bounds s ρ x r hρ hρ'.le y
    exact lo.trans hi
  have ht (y : Index V C) : 0 ≤ ratio x r s ρ y := (ratio_bounds x r hρ hρ' y).1
  have hK := Masks.score_cost D.μ (mass s x) g (ratio x r s ρ) (D.M x) (D.U x r)
    Z n D.nonneg hm (D.M_nonneg x) (D.U_nonneg x r hρ hρ')
    (fun y j => by rw [D.restricted_avg]; rfl) (D.full_avg x) hb.product
  have hgn : 0 ≤ Masks.avg (mass s x) (fun y => g y ^ 2) :=
    sum_nonneg fun y _ => mul_nonneg (hm y) (sq_nonneg _)
  by_cases hr : regular
  · simp only [H, hr, if_true, normalized_correction _ _ _ _ hA]
    have hm0 := base_positive x hs
    have ht0 : 0 < ratio x r s ρ base := div_pos (u_base_positive x r hρ hρ' hs) hm0
    apply Masks.corrected_cost _ _ _ _ _ hm ht hm0 ht0 hK
    refine (Masks.reconstruction_sq _ _ g _ _ Z n (D.full_avg x)
      (D.U_mass_support x r hρ hρ') D.nonneg (D.M_nonneg x) hb.full).trans ?_
    unfold ratio
    rw [mul_assoc T, mul_div_cancel₀ _ hm0.ne', mul_right_comm L]
    exact mul_le_mul_of_nonneg_right (hb.residual hr) hgn
  · simp [H, hr]
    have hh : (n : ℝ) ^ 2 * B ≤ 2 * ((n : ℝ) ^ 2 * B + T) := by
      linarith [show 0 ≤ (n : ℝ) ^ 2 * B by positivity]
    exact hK.trans (mul_le_mul_of_nonneg_right hh hgn)

variable (v : V → Option C) (G : SimpleGraph V) [DecidableRel G.Adj]
  (L : V → Finset C) (i : V) (d : C) (F : (V → C) → ℝ)

/-- Weighted score estimate for the actual proper-coloring parent. -/
theorem parent_cost (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card < Fintype.card C)
    (hr : G.neighborFinset i ⊆ s) (hl : L i = Reports.legal (s \ G.neighborFinset i) v)
    (hne : (Ω G L).Nonempty) (center : ℝ) (regular : ↥(Ω G L) → Bool)
    (Z : ↥(Ω G L) → W → ℝ) (n : ℕ) {B L₀ T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hb : ∀ σ : ↥(Ω G L), D.Bounds (slots v G i σ.val) (G.neighborFinset i)
      (Z σ) n (regular σ) B L₀ T) :
    let P := D.parent v G L i d F hρ hρ' hs hr hl hne center regular Z n
    P.cost ≤ 2 * ((n : ℝ) ^ 2 * B + T) * P.loss := by
  intro P
  unfold Masks.Parent.cost Masks.Parent.loss
  change (∑ σ, P.μ σ * _) ≤ _ * (∑ σ, P.μ σ * _)
  rw [mul_sum]
  apply sum_le_sum
  intro σ _
  rw [mul_left_comm _ (P.μ σ)]
  apply mul_le_mul_of_nonneg_left _ (P.μ_nonneg σ)
  have ha : (0 : ℝ) < availCard G L σ.val i := Nat.cast_pos.mpr (availCard_pos σ.property i)
  have ht := D.H_cost _ _ hρ hρ' hs P.g (Z σ) n (regular σ) hB hT ha (hb σ)
  simp only [← chance_eq] at ht
  exact ht

end Endpoint.JointReport.Draw
end
