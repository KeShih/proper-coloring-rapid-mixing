import Endpoint.ExploreTreeGeometryBins
import Endpoint.ExploreTreeGeometryDyadic
import Endpoint.ExploreTreeGeometryLeaves

/-! # Incidences left in undiscovered core blocks

When a bin succeeds, no user from that bin remains in an undiscovered block.
When a bin fails, the final number of such users is below the threshold computed
from the full bin. The following bounds apply to either case.
-/

namespace Endpoint.Explore

open Finset Geometry

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] {q ℓ₀ : ℕ} {b Q ξ : ℝ}

/-- The two endpoints of a bin charge the remaining incidence to the full
bin's boundary and a geometric error independent of its size. -/
theorem residual_bin (Y P E : Finset V) (ℓ : ℕ) (hq : 0 < q) (hQ : 0 ≤ Q)
    (hc : (incidenceBin G Y P q ξ ℓ ∩ E).card <
      ⌈Q * ((incidenceBin G Y P q ξ ℓ).card / (q : ℝ) + ℓ + 1)⌉₊) :
    edges G (incidenceBin G Y P q ξ ℓ ∩ E) Y ≤
      2 * Q / q * edges G (incidenceBin G Y P q ξ ℓ) Y +
      Q * q * ((1/2:ℝ)^ℓ * (ℓ + 1:ℝ)) := by
  let A := incidenceBin G Y P q ξ ℓ
  let r := (1/2:ℝ)^ℓ
  have h₁ : (A.card : ℝ) * (r*q) ≤ 2 * edges G A Y := by
    have h (v : V) (hv : v ∈ A) : r*q ≤ 2 * degreeIn G Y v := by
      have hx := (mem_filter.mp hv).2.1
      rw [pow_succ] at hx
      dsimp [r]
      linarith only [hx]
    simpa [← mul_sum, edges] using sum_le_sum h
  have h₂ : edges G (A ∩ E) Y ≤ ((A ∩ E).card : ℝ) * (r*q) := by
    have h (v : V) (hv : v ∈ A ∩ E) : degreeIn G Y v ≤ r*q :=
      (le_min_iff.mp (mem_filter.mp (mem_inter.mp hv).1).2.2).1
    simpa [edges] using sum_le_sum h
  calc
    _ ≤ Q * (A.card / (q : ℝ) + ℓ + 1) * (r*q) :=
      h₂.trans (mul_le_mul_of_nonneg_right (Nat.lt_ceil.mp hc).le (by unfold r; positivity))
    _ = Q / q * (A.card * (r*q)) + Q*q * (r * (ℓ + 1:ℝ)) := by ring
    _ ≤ Q / q * (2 * edges G A Y) + Q*q * (r * (ℓ + 1:ℝ)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) _
    _ = _ := by unfold A r; ring

/-- The geometric and boundary terms account for all positive-incidence users. -/
theorem residual_incidence_bound (Y P E : Finset V) (hq : 0 < q) (hQ : 0 ≤ Q)
    (hξ : ξ ≤ (1/2:ℝ)^ℓ₀) (hbd : edges G Y Yᶜ ≤ b * (q : ℝ)^2)
    (hP : P ⊆ Yᶜ) (hE : E ⊆ P) (hd : ∀ v ∈ E, degreeIn G Y v ≤ ξ*q)
    (hc : ∀ ℓ ∈ Ico ℓ₀ q, (incidenceBin G Y P q ξ ℓ ∩ E).card <
      ⌈Q * ((incidenceBin G Y P q ξ ℓ).card / (q : ℝ) + ℓ + 1)⌉₊) :
    edges G E Y ≤ q * Q * (2*b + (1/2:ℝ)^ℓ₀ * (2*ℓ₀ + 4)) := by
  let T := Ico ℓ₀ q
  let A := incidenceBin G Y P q ξ
  let B := fun ℓ => A ℓ ∩ E
  have dis := incidenceBin_disjoint G Y P q ξ T
  have dis' : Set.PairwiseDisjoint (T : Set ℕ) B := by
    intro i hi j hj hij
    exact (dis hi hj hij).mono inter_subset_left inter_subset_left
  have he : edges G E Y = ∑ ℓ ∈ T, edges G (B ℓ) Y := by
    unfold edges
    rw [← sum_biUnion dis']
    symm
    apply sum_subset (biUnion_subset.mpr fun _ _ => inter_subset_right)
    intro v hv hnot
    apply le_antisymm _ (degreeIn_nonneg G Y v)
    by_contra! hpos
    obtain ⟨ℓ, hℓ, hbin⟩ := mem_biUnion.mp
      (incidenceBin_cover G Y P hξ (hE hv) hpos (hd v hv))
    exact hnot (mem_biUnion.mpr ⟨ℓ, hℓ, mem_inter.mpr ⟨hbin, hv⟩⟩)
  have htotal : ∑ ℓ ∈ T, edges G (A ℓ) Y ≤ b * (q:ℝ)^2 := by
    have hsub : T.biUnion A ⊆ P := biUnion_subset.mpr fun _ _ => filter_subset _ _
    unfold edges
    rw [← sum_biUnion dis]
    exact (edges_mono_left G hsub Y).trans (test_boundary G Y P hP hbd)
  rw [he]
  refine (sum_le_sum fun ℓ hℓ => residual_bin G Y P E ℓ hq hQ (hc ℓ hℓ)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 2*Q/q))
    (mul_le_mul_of_nonneg_left (dyadic_tail ℓ₀ q) (by positivity : 0 ≤ Q*q))).trans_eq ?_
  field_simp

/-- The residual core incidence is at most one hundredth of the palette.
Use `exists_dyadic_cutoff` to choose the cutoff independently of the graph. -/
theorem residual_incidence (Y P E : Finset V) (hq : 0 < q) (hQ : 0 ≤ Q)
    (hξ : ξ ≤ (1/2:ℝ)^ℓ₀) (hbd : edges G Y Yᶜ ≤ b * (q : ℝ)^2)
    (hP : P ⊆ Yᶜ) (hE : E ⊆ P) (hd : ∀ v ∈ E, degreeIn G Y v ≤ ξ*q)
    (hc : ∀ ℓ ∈ Ico ℓ₀ q, (incidenceBin G Y P q ξ ℓ ∩ E).card <
      ⌈Q * ((incidenceBin G Y P q ξ ℓ).card / (q : ℝ) + ℓ + 1)⌉₊)
    (hcut : Q * (2*b + (1/2:ℝ)^ℓ₀ * (2*ℓ₀ + 4)) ≤ 0.01) :
    edges G E Y ≤ 0.01 * q := by
  refine (residual_incidence_bound G Y P E hq hQ hξ hbd hP hE hd hc).trans ?_
  rw [mul_assoc, mul_comm (0.01:ℝ)]
  exact mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _)

end

end Endpoint.Explore
