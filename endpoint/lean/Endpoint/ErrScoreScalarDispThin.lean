import Endpoint.ErrScoreScalarDisp
import Endpoint.ErrScoreScalarDispCat
import Endpoint.ThinningMomentBound

/-! # Averaging over a third mask on the unused slots -/

open Finset
noncomputable section

namespace Endpoint.Thinning

open Moments

variable {V : Type*} [DecidableEq V]

private theorem avg_blend (s : Finset V) (r d c : ℝ) (i : V) (f : Finset V → ℝ) :
    (1-c) * avg s r (blend d i f) + c * avg s r f = avg s r (blend ((1-c)*d) i f) := by
  unfold avg blend
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem thinned_complement (s A : Finset V) (c d : ℝ) (f : Finset V → ℝ) :
    avg s c (fun R => avg ((s \ A) \ R) d f) = avg (s \ A) ((1-c)*d) f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [avg, prob]
  | @insert i s hi ih =>
    rw [avg_insert hi]
    by_cases h : i ∈ A
    · have hiA : insert i s \ A = s \ A := by
        ext j
        by_cases hji : j = i <;> simp [hji,h]
      rw [hiA, ← ih]
      apply sum_congr rfl
      intro R hR
      have hsi : (s \ A) \ insert i R = (s \ A) \ R := by
        ext j
        by_cases hji : j = i <;> simp [hji,hi]
      rw [blend, hsi]
      ring
    have hiA : insert i s \ A = insert i (s \ A) := by
      ext j
      by_cases hji : j = i <;> simp [hji,h]
    have his : i ∉ s \ A := notMem_mono sdiff_subset hi
    rw [hiA, avg_insert his, ← ih]
    apply sum_congr rfl
    intro R hR
    have hir := notMem_mono (mem_powerset.mp hR) hi
    have hsR : insert i (s \ A) \ R = insert i ((s \ A) \ R) := by
      ext j
      by_cases hji : j = i <;> simp [hji,hir]
    have hsI : insert i (s \ A) \ insert i R = (s \ A) \ R := by
      ext j
      by_cases hji : j = i <;> simp [hji,hi]
    rw [blend, hsR, hsI, avg_insert (notMem_mono sdiff_subset his), avg_blend]

end Endpoint.Thinning

namespace Endpoint.Masks.Dispersion

open JointReport

variable {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y]

private def maskProb (s : Finset V) (r : ℝ) (R : Finset V) : ℝ :=
  if R ⊆ s then Thinning.prob s r R else 0

omit [Fintype V] in
private lemma maskProb_nonneg (s : Finset V) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (R : Finset V) : 0 ≤ maskProb s r R :=
  ite_nonneg (Thinning.prob_nonneg s r hr hr' R) le_rfl

private lemma maskProb_avg (s : Finset V) (r : ℝ) (f : Finset V → ℝ) :
    avg (maskProb s r) f = Thinning.avg s r f := by
  have he : univ.filter (fun R => R ⊆ s) = s.powerset := by ext; simp
  simp only [avg, maskProb, ite_mul, zero_mul, ← sum_filter, he, Thinning.avg]

private lemma third_marginal (s : Finset V) {ρ : ℝ} (hr : 0 ≤ ρ) (hs : 9*ρ ≤ 1/8)
    (f : Finset V → Finset V → ℝ) :
    avg (maskProb s ρ) (fun R => avg (maskProb s ρ) fun Q =>
      avg (maskProb ((s \ R) \ Q) (ρ / (1-ρ)^2)) (f R)) =
        avg (categorical s hr hs).μ
          (fun w => f ((categorical s hr hs).R w 0) ((categorical s hr hs).R w 1)) := by
  have hd : 0 < 1 - ρ := by linarith
  have he : (1-ρ) * (ρ / (1-ρ)^2) = ρ / (1-ρ) := by field_simp
  simp only [maskProb_avg, Thinning.thinned_complement, he, categorical_pair]

theorem disjoint_bound (s : Finset V) {ρ : ℝ} (hr : 0 ≤ ρ) (hs : 9*ρ ≤ 1/8)
    (e : Y → ℝ) (U : Finset V → Y → ℝ)
    (hu : ∀ R z, 0 ≤ U R z) {L B : ℝ} (hb : ∀ R ⊆ s, (∑ z, U R z) ≤ B)
    (hl : ∀ R ⊆ s, ∀ Q ⊆ s, (∑ z, U R z) ≠ 0 → (∑ z, U Q z) ≠ 0 →
      L ≤ Thinning.avg ((s \ R) \ Q) (ρ / (1-ρ)^2) (fun T => ∑ z, U T z)) :
    let D := categorical s hr hs
    let u := fun z => Thinning.avg s ρ (fun R => U R z)
    L * diffSq e u u ≤ 4 * B * avg D.μ (fun w => diffSq e (U (D.R w 0)) (U (D.R w 1))) := by
  intro D u
  let μ := maskProb s ρ
  let b : Finset V → Finset V → Finset V → ℝ :=
    fun R Q => maskProb ((s \ R) \ Q) (ρ / (1-ρ)^2)
  let H := fun R Q => diffSq e (U R) (U Q)
  let M := avg D.μ (fun w => H (D.R w 0) (D.R w 1))
  have h₁ : avg μ (fun R => avg μ (fun Q => avg (b R Q) (H R))) = M :=
    third_marginal s hr hs H
  have h₂ : avg μ (fun R => avg μ (fun Q => avg (b R Q) (H Q))) = M := by
    rw [avg_swap μ μ (fun R Q => avg (b R Q) (H Q))]
    refine Eq.trans ?_ h₁
    apply congrArg (avg μ)
    funext R
    apply congrArg (avg μ)
    funext Q
    have h : (s \ R) \ Q = (s \ Q) \ R := by ext; simp; tauto
    simp only [b, h]
  have hp : 0 < 1-ρ := by linarith
  have hd : ρ / (1-ρ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ρ]
  have h (R : Finset V) (hR : R ⊆ s) (Q : Finset V) (hQ : Q ⊆ s) :
      L * H R Q ≤ 2 * B * (avg (b R Q) (H R) + avg (b R Q) (H Q)) := by
    refine bridge_bound e _ U (maskProb_nonneg _ (by positivity) hd) hu R Q
      (hb R hR) (hb Q hQ) ?_
    rw [maskProb_avg]
    exact hl R hR Q hQ
  have hμ : ∀ R, 0 ≤ μ R := maskProb_nonneg s hr (by linarith)
  have hfull (R Q : Finset V) :
      μ R * (μ Q * (L * H R Q)) ≤
      μ R * (μ Q * (2 * B * (avg (b R Q) (H R) + avg (b R Q) (H Q)))) := by
    by_cases hR : R ⊆ s
    · by_cases hQ : Q ⊆ s
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h R hR Q hQ) (hμ Q)) (hμ R)
      simp [μ, maskProb, hQ]
    simp [μ, maskProb, hR]
  have he (R : Finset V) := sum_le_sum (s := univ) (fun Q _ => hfull R Q)
  have hsum := sum_le_sum (s := univ) (fun R _ => he R)
  have hleft : u = fun z => avg μ (fun R => U R z) := by
    funext z
    rw [show μ = maskProb s ρ from rfl, maskProb_avg]
  rw [hleft, independent]
  change L * (avg μ fun R => avg μ (H R)) ≤ 4 * B * M
  have hsum' : L * (avg μ fun R => avg μ (H R)) ≤
      2 * B * (avg μ (fun R => avg μ (fun Q => avg (b R Q) (H R))) +
        avg μ (fun R => avg μ (fun Q => avg (b R Q) (H Q)))) := by
    simp only [avg, mul_add, sum_add_distrib, mul_sum] at hsum ⊢
    simpa only [mul_left_comm L, mul_left_comm (2*B)] using hsum
  rw [h₁,h₂] at hsum'
  exact hsum'.trans_eq (by ring)

end Endpoint.Masks.Dispersion
