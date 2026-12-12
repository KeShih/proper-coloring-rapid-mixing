import Endpoint.Forest

/-! # Elimination of the centered current on a three-color extension fiber -/

open Finset

namespace Endpoint.Forest

noncomputable section

variable {S I K : Type*}

def fiberEnergy (F : Finset S) (τ : ℝ) (g : S → ℝ) : ℝ :=
  if τ = 1 ∧ F.card = 2 then
    2 * ((∑ i ∈ F, g i)^2 - ∑ i ∈ F, (g i)^2)
  else 2 * ∑ i ∈ F, (g i)^2

lemma two_values {F : Finset S} (hc : F.card = 2) (g z : S → ℝ)
    (hz : ∑ i ∈ F, z i = 0) :
    fiberEnergy F 1 g ≤
      2 * (∑ i ∈ F, (g i + z i)^2) - 2 * 1 / F.card * ∑ i ∈ F, (z i)^2 := by
  classical
  unfold fiberEnergy
  rw [if_pos ⟨rfl, hc⟩, hc]
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hc
  simp [hxy] at hz ⊢
  rw [show z y = -z x by linarith]
  linarith only [sq_nonneg (z x + g x - g y)]

lemma saturated_fiber {F : Finset S} {τ : ℝ} (hc : (F.card : ℝ) = τ)
    (g z : S → ℝ) (hz : ∑ i ∈ F, z i = 0)
    (hg : ∀ i ∈ F, ∀ j ∈ F, g i = g j) :
    fiberEnergy F τ g ≤
      2 * (∑ i ∈ F, (g i + z i)^2) - 2 * τ / F.card * ∑ i ∈ F, (z i)^2 := by
  have h : ¬ (τ = 1 ∧ F.card = 2) := by
    rintro ⟨rfl, h⟩
    norm_num [h] at hc
  rw [fiberEnergy, if_neg h]
  rcases F.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · simp [he]
  rw [sum_congr rfl (show ∀ j ∈ F, g j ^ 2 = g i ^ 2 from
    fun j hj => by rw [hg j hj i hi]),
    sum_congr rfl (show ∀ j ∈ F, (g j + z j)^2 = (g i + z j)^2 from
    fun j hj => by rw [hg j hj i hi])]
  exact constant_fiber hz _ hc.ge

variable [Fintype K] [Fintype S] [Fintype I] [DecidableEq I]

theorem bracket_of_energy {A : K → S → ℝ} {b d : K → ℝ} {π : S → I} {τ : ℝ}
    (hc : ∀ j, ((fiber π j).card : ℝ) = τ ∨ τ = 1 ∧ (fiber π j).card = 2)
    (h : ∀ u : I → ℝ, let v := slow A b (u ∘ π)
                       let g := total A v
                       (∀ j, ((fiber π j).card : ℝ) = τ →
                         ∀ x ∈ fiber π j, ∀ y ∈ fiber π j, g x = g y) ∧
                         cost d v ≤ ∑ j, fiberEnergy (fiber π j) τ g) :
    Bracket A b d π τ := by
  intro u z hz v
  obtain ⟨hg, hle⟩ := h u
  apply hle.trans
  rw [← sum_fiberwise univ π (fun i => (total A v i + z i)^2), mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rcases hc j with he | ⟨rfl, he⟩
  · exact saturated_fiber he _ z (hz j) (hg j he)
  · exact two_values he _ z (hz j)

end

end Endpoint.Forest
