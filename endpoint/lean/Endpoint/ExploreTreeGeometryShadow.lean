import Endpoint.ExploreTreeGeometryGraph

/-! # Exponential cost of the exterior shadow in a discovery log -/

namespace Endpoint.Explore.GraphTests

open Finset Real

noncomputable section

variable {V A B : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  (h : GraphTests V A q) (G : SimpleGraph V) [DecidableRel G.Adj]
  (r : Log A (GraphStage q))

/-- Distinct nonadjacent rows of the island. Outside the island the list is empty. -/
def shadowPartners (Y : Finset V) (i : V) : Finset V :=
  Y.filter fun j => i ∈ Y ∧ i ≠ j ∧ ¬ G.Adj i j

omit [Fintype V] in
theorem shadowPartners_symm (Y : Finset V) (i j : V)
    (hj : j ∈ shadowPartners G Y i) : i ∈ shadowPartners G Y j := by
  obtain ⟨hj, hi, hne, hna⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hi, hj, hne.symm, fun hadj => hna hadj.symm⟩

theorem shadowPartners_eq (Y : Finset V) (i : V) (hi : i ∈ Y) :
    shadowPartners G Y i = Y \ Geometry.closed G i := by
  ext j
  simp [shadowPartners, Geometry.closed, hi, ne_comm]

theorem shadow_score_nonneg (Y : Finset V) (N : V → Finset V) (rows : Finset V) :
    0 ≤ ∑ i ∈ rows, shadow N (Y ∩ r.success.biUnion (h.tested G)) i :=
  sum_nonneg fun i _ => shadow_nonneg _ _ i

/-- Different islands can have different types of labeled supports. Each
position in the union of successful tests contributes to at most one island. -/
theorem shadow_budget {Z : B → Type*} [∀ b, Fintype (Z b)]
    (J : Finset B) (Y : B → Finset V) (N : B → V → Finset V)
    (M : ℝ) (hM : 0 ≤ M) (hq : 0 < q)
    (hsize : (r.success.biUnion (h.tested G)).card ≤
      3*q*(∑ i ∈ r.found, (h.users i).card))
    (hdis : Set.PairwiseDisjoint (J : Set B) Y)
    (hN : ∀ b i j, j ∈ N b i → i ∈ N b j)
    (w : ∀ b, Z b → ℝ) (rows : ∀ b, Z b → Finset V)
    (hw : ∀ b ∈ J, ∀ z, 0 ≤ w b z) (hY : ∀ b ∈ J, ∀ z, rows b z ⊆ Y b)
    (hh : ∀ b ∈ J, ∀ i ∈ Y b, hit (w b) (rows b) 1 i ≤ M / q) :
    ∑ b ∈ J, ∑ z, w b z *
      (exp (∑ i ∈ rows b z, shadow (N b) (Y b ∩ r.success.biUnion (h.tested G)) i) - 1)
      ≤ 3 * M * ((∑ i ∈ r.found, (h.users i).card) : ℕ) := by
  let T (b : B) := Y b ∩ r.success.biUnion (h.tested G)
  have hd : Set.PairwiseDisjoint (J : Set B) T := by
    intro b hb c hc hbc
    exact (hdis hb hc hbc).mono inter_subset_left inter_subset_left
  have ht : J.biUnion T ⊆ r.success.biUnion (h.tested G) :=
    biUnion_subset.mpr fun _ _ => inter_subset_right
  refine (sum_le_sum fun b hb => shadow_exp (N b) (Y b) (T b) (hN b)
    (w b) (rows b) (M / q) (by positivity) (hw b hb) (hY b hb) (hh b hb)).trans ?_
  rw [← mul_sum, ← Nat.cast_sum, ← card_biUnion hd]
  refine (mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card ht).trans hsize))
    (by positivity : 0 ≤ M / q)).trans ?_
  push_cast
  exact le_of_eq (by field_simp)

end

end Endpoint.Explore.GraphTests
