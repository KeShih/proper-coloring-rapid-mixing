import Endpoint.HistoryCovOrder
import Endpoint.HistoryLossStep
import Endpoint.JointReportParent

/-! # Conditional losses and covariance in a live frame -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.History.Frame

open ReportLaw JointReport Masks

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (A : Frame V C) (d : C) (F : (V → C) → ℝ) (i : V)
    (P : Parent ↥A.space (Index V C)) (hi : A.live i)
    (hμ : ∀ σ, P.μ σ = 1 / (A.space.card : ℝ))
    (hF : ∀ σ, P.F σ = F σ.val)
    (hp : ∀ σ y, P.p σ y = A.likelihood i y σ.val)
    (he : ∀ y, P.e y = childMean A.graph A.palette i d F y)

include hμ in
private lemma uniform_avg (f : (V → C) → ℝ) :
    avg P.μ (fun σ => f σ.val) = finE A.space f := by
  simp only [avg,hμ,← mul_sum,sum_coe_sort,finE,div_eq_inv_mul,mul_one]

include hi hμ hp in
private lemma by_report (g : ↥A.space → Index V C → ℝ) (u : Index V C → (V → C) → ℝ)
    (hu : ∀ σ y, A.likelihood i y σ.val ≠ 0 → g σ y = u y σ.val) :
    avg P.μ (fun σ => avg (P.p σ) (g σ)) =
      ∑ y, finE A.space (fun σ => A.prob i (some y) σ * u y σ) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← A.uniform_avg P hμ]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : A.likelihood i y σ.val = 0
  · simp only [hp, prob, if_pos hi, h, zero_mul]
  · simp only [hu σ y h, hp, prob, if_pos hi]

include hi he in
private lemma event_mean (y : Index V C) (hy : A.eventMass i (some y) ≠ 0) :
    P.e y = finE (A.next i d (some y)).space (A.update i (some y) F) := by
  have hpos : A.possible i y := by
    by_contra hn
    apply hy
    unfold eventMass finE
    rw [sum_eq_zero, zero_div]
    intro σ hσ
    simp only [prob, if_pos hi]
    by_contra h
    exact hn ⟨σ,hσ,h⟩
  rw [he,next,dif_pos ⟨hi,hpos⟩]
  rfl

private lemma cov_push (y : Index V C) (a : ℝ) (H : (V → C) → ℝ) :
    finE A.space (fun σ => A.prob i (some y) σ *
      ((F σ - a) * H (outcome i d (some y) σ))) =
    A.eventMass i (some y) * finE (A.next i d (some y)).space
      (fun τ => (A.update i (some y) F τ - a) * H τ) := by
  simp_rw [sub_mul, mul_sub,finE_sub]
  rw [A.eventMass_mean d F i (some y) H,
    A.eventMass_push d i (some y) (fun τ => a * H τ),mul_sub]

include hi hμ hF hp he

/-- A score evaluated at the projected coloring has the same centered
cross moment in the parent law and the child law. The restricted share
can only increase the cost of its second moment. -/
theorem parent_local (score : Index V C → (V → C) → ℝ)
    (hs : ∀ y σ, A.likelihood i y σ.val ≠ 0 → P.H σ y = score y (outcome i d (some y) σ.val)) :
    P.loss = A.reportLoss d F i ∧
    P.covariance = ∑ y : Index V C, A.eventMass i (some y) *
      A.eventCov d F i (some y) (score y) ∧
    (∑ y : Index V C, A.eventMass i (some y) * A.eventSq d i (some y) (score y)) ≤ P.cost := by
  have hav : avg P.μ P.F = finE A.space F := by
    rw [funext hF]
    exact A.uniform_avg P hμ F
  refine ⟨?_, ?_, ?_⟩
  · unfold Parent.loss
    rw [A.by_report i P hi hμ hp _ (fun y _ => P.g y ^ 2) (fun _ _ _ => rfl),
        reportLoss, Fintype.sum_option]
    have hn : A.eventMass i none = 0 := by simp [eventMass, prob, hi, finE]
    rw [hn, zero_mul, zero_add]
    refine sum_congr rfl fun y _ => ?_
    have hconst : finE A.space (fun σ => A.prob i (some y) σ * P.g y ^ 2) =
        A.eventMass i (some y) * P.g y ^ 2 := by
      unfold eventMass finE
      rw [← sum_mul,div_mul_eq_mul_div]
    rw [hconst]
    by_cases hy : A.eventMass i (some y) = 0
    · rw [hy, zero_mul,zero_mul]
    rw [Parent.g,hav,A.event_mean d F i P hi he y hy]
  · unfold Parent.covariance
    rw [A.by_report i P hi hμ hp _ (fun y σ => (F σ - P.e y) *
      score y (outcome i d (some y) σ)) (fun σ y h => by rw [hF,hs y σ h])]
    refine sum_congr rfl fun y _ => ?_
    rw [A.cov_push d F i y (P.e y) (score y)]
    by_cases hy : A.eventMass i (some y) = 0
    · rw [hy, zero_mul,zero_mul]
    rw [A.event_mean d F i P hi he y hy,eventCov]
  · calc
      _ = avg P.μ (fun σ => avg (P.p σ) (fun y => P.H σ y ^ 2)) := by
        rw [A.by_report i P hi hμ hp _ (fun y σ => score y (outcome i d (some y) σ) ^ 2)
          (fun σ y h => by rw [hs y σ h])]
        exact sum_congr rfl fun y _ =>
          (A.eventMass_push d i (some y) (fun τ => score y τ ^ 2)).symm
      _ ≤ P.cost := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (P.p_nonneg σ y)) (P.μ_nonneg σ)
        rcases (P.t_nonneg σ y).eq_or_lt with hz|ht
        · simp [P.support σ y hz.symm]
        exact (le_div_iff₀ ht).mpr (mul_le_of_le_one_right (sq_nonneg _) (P.t_le σ y))

end Endpoint.History.Frame
