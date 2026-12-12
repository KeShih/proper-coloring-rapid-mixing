import Endpoint.ErrScoreScalarDispThin
import Endpoint.ErrScorePairDraw
import Endpoint.DrawEstimateRaw

/-! # Regular dispersion for the categorical restricted reports -/

open Finset
noncomputable section

namespace Endpoint.Masks.Dispersion

open JointReport ReportLaw

variable {V C W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ}

lemma pair_cost_identity (D : Draw s ρ W) (x : V → Option C) (r : Finset V)
    {A : ℝ} (hA : 0 < A) (hq : 0 < (Fintype.card C : ℝ)) (e : Index V C → ℝ) :
    avg D.μ (fun w => diffSq e (D.U x r w 0) (D.U x r w 1)) =
      A * Fintype.card C * compareCost (D.pairK x r A) e := by
  unfold diffSq avg compareCost Draw.pairK
  simp only [avg, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  field_simp

def BridgeMass (s : Finset V) (ρ : ℝ) (x : V → Option C) (r : Finset V) (c : ℝ) :=
  ∀ I ⊆ s, (I.card : ℝ) ≤ 4 * ρ * Fintype.card C →
    c * Fintype.card C ≤ Thinning.avg (s \ I) (ρ / (1-ρ)^2)
      (fun T => ∑ z, Thinning.restrictedMass s ρ x r T z)

private lemma retained_card (x : V → Option C) (r T : Finset V)
    (h : (∑ z, Thinning.restrictedMass s ρ x r T z) ≠ 0) :
    (T.card : ℝ) ≤ 2 * ρ * Fintype.card C := by
  by_contra hc
  exact h (by simp [Thinning.restrictedMass, Thinning.restrictedWeight, hc])

theorem report_dispersion (x : V → Option C) (r : Finset V)
    (hs : s.card < Fintype.card C) (hr : 0 < ρ) (hr' : 9*ρ ≤ 1/8)
    {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (e : Index V C → ℝ)
    (hl : c * Fintype.card C ≤ ∑ z, Thinning.u s ρ x r z)
    (hm : BridgeMass s ρ x r c) :
    let p := fun y => mass s x y / A
    let t := ratio x r s ρ
    let D := categorical s hr.le hr'
    avg p (fun y => t y * (e y - avg p (fun z => t z * e z) / avg p t)^2) ≤
      2 * (1 + 2/ρ^2) / c^2 * compareCost (D.pairK x r A) e := by
  intro p t D
  have hρ : ρ ≤ 1 := by linarith
  have hq : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hs
  let U := Thinning.restrictedMass s ρ x r
  have hu (R : Finset V) (z : Index V C) : 0 ≤ U R z := by
    unfold U Thinning.restrictedMass
    exact ite_nonneg (Thinning.restrictedWeight_bounds s ρ r hr hρ R z).1 le_rfl
  have hb (R : Finset V) (hR : R ⊆ s) : (∑ z, U R z) ≤ (1 + 2 / ρ^2)*Fintype.card C :=
    Thinning.restricted_raw_bound s R x r hs.le hR hr hρ
  refine centered_bound e p t A c (1 + 2/ρ^2) _ _ (Thinning.u s ρ x r) hA hc hq
    (fun z => (Thinning.restricted_bounds s ρ x r hr hρ z).1) ?_ hl ?_
  · intro y
    unfold p t ratio
    by_cases hy : mass s x y = 0
    · obtain ⟨h1,h2⟩ := Thinning.restricted_bounds s ρ x r hr hρ y
      simp [hy, le_antisymm (h2.trans_eq hy) h1]
    field_simp
  · rw [← pair_cost_identity D x r hA hq e]
    refine disjoint_bound s hr.le hr' e U hu hb ?_
    intro R hR Q hQ he he'
    have hc' : ((R ∪ Q).card : ℝ) ≤ 4 * ρ * Fintype.card C := by
      have hsum : ((R ∪ Q).card : ℝ) ≤ (R.card : ℝ) + Q.card := by
        exact_mod_cast card_union_le R Q
      linarith only [hsum, retained_card x r R he, retained_card x r Q he']
    rw [show (s \ R) \ Q = s \ (R ∪ Q) by ext; simp; tauto]
    exact hm _ (union_subset hR hQ) hc'

end Endpoint.Masks.Dispersion
