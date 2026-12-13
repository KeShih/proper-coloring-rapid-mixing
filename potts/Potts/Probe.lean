import Endpoint.ForestTheorem

/-! The signed weighted estimate uses the proof in SpareOne.Coercivity.
The three Potts results use additional arguments outside this file. -/

open Finset Filter Topology ColoringFiveQuarters
open Endpoint Endpoint.Pinning Endpoint.Forest Endpoint.Palette

namespace Potts.Probe

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ)

/-- Apply the three-label induction and sum over all triple exteriors.
No spare or positivity assumption on the lists enters this step. -/
theorem weighted_curvature
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w)
    (c : Walsh.Mode (B G L s σ) → Finset V)
    (hc : Wins (Walsh.trees (B G L s σ)) (fun d => ∑ i ∈ d, w i) c)
    (f : ↥(pinned G L s σ) → ℝ) :
    cost (fun k => ∑ i ∈ c k, spare G L s σ i)
      (slow (Walsh.rows (B G L s σ)) (Palette.mass G L s σ w) f) ≤
    2 * ∑ x, (total (Walsh.rows (B G L s σ))
      (slow (Walsh.rows (B G L s σ)) (Palette.mass G L s σ w) f) x)^2 := by
  let Q := (univ.biUnion L) ∪ range 3
  have hQ : 3 ≤ Q.card := by
    simpa only [card_range] using card_le_card (show range 3 ⊆ Q from subset_union_right)
  have hsub : ∀ i, L i ⊆ Q := fun i _ hi =>
    mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  refine weighted_bound G L s σ w c f hQ hsub hc ?_ ?_
  · exact fun T hT e => double_energy.remaining.weighted G L s σ T e
      (mem_powersetCard.mp hT).2 w hw hg
  · exact fun _ _ _ _ hd => disjoint_mass G L s σ w f hd hw

/-- Merging two winning components leaves the new current AND the difference.
The variables U and V are the old currents. -/
theorem merge_retention (s t U V : ℝ) (hs : 0 < s) (ht : 0 < t) :
    let J := (s*U + t*V)/(s+t)
    (U+V-J)^2 + J^2 ≤ U^2+V^2 := by
  intro J
  have e : U^2+V^2 - ((U+V-J)^2 + J^2) = 2*s*t*(U-V)^2 / (s+t)^2 := by
    dsimp [J]
    have hp : s+t ≠ 0 := by positivity
    field_simp
    ring
  exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ 2*s*t*(U-V)^2 / (s+t)^2))

/-- Covers both intermediate intervals when the merged component loses. -/
theorem intermediate_bound (a b U V : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b ≤ 1) : (a*U + b*V)^2 ≤ U^2 + V^2 := by
  have h : (a*U+b*V)^2 ≤ (a+b)*(a*U^2+b*V^2) := by
    nlinarith only [show 0 ≤ a*b*(U-V)^2 by positivity]
  refine h.trans ((mul_le_of_le_one_left (by positivity) hs).trans ?_)
  exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith))

/-- Conditional flag variance leaves the monochromatic weight times the
averaged charge. D is the counting sum of squared differences. -/
theorem edge_payment (B C₀ C₁ D : ℝ) (hB : 0 ≤ B) (hb : B ≤ 1)
    (toggle : 2*D+C₁ ≤ C₀) :
    B * (B*C₀ + (1-B)*C₁) ≤ B*C₀ - 2*B*(1-B)*D := by
  nlinarith only [mul_le_mul_of_nonneg_left toggle
    (mul_nonneg hB (sub_nonneg.mpr hb))]

/-- Charged mass for a winning tree of total mass m, coefficient c and
total effective spare v. The required lower bound is proportional to m. -/
theorem mass_scaling (v m c a : ℝ) (hm : 0 < m) (hs : a*m ≤ v) :
    a*(c^2/m) ≤ v*(c/m)^2 := by
  calc
    _ = (a*m)*(c/m)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)

end Potts.Probe

