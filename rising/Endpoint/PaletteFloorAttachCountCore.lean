import Endpoint.PaletteFloorBoundary

/-! # Counting the color pairs blocked by exterior edges -/

open Finset
open scoped Classical

namespace Endpoint.PaletteFloor.Attach

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (x : V → ℕ)

omit [Fintype V] [DecidableEq V] in
private lemma one_pair (U : Finset V) (T : Finset ℕ) (hinj : Set.InjOn x U) (a b : ℕ) :
    ((U ×ˢ T).filter (fun p => a = x p.1 ∧ b = p.2)).card ≤ 1 := by
  rw [card_le_one]
  intro p hp p' hp'
  obtain ⟨h, h₁, h₂⟩ := mem_filter.mp hp
  obtain ⟨h', h₁', h₂'⟩ := mem_filter.mp hp'
  exact Prod.ext (hinj (mem_product.mp h).1 (mem_product.mp h').1 (h₁.symm.trans h₁'))
    (h₂.symm.trans h₂')

theorem count_after_edges (U : Finset V) (T : Finset ℕ) (hinj : Set.InjOn x U) :
    U.card * T.card ≤
      ((U ×ˢ T).filter fun p => ∀ i ∈ Y, ∀ j ∈ G.neighborFinset i \ Y,
        (x i = x p.1 → x j ≠ p.2) ∧ (x i = p.2 → x j ≠ x p.1)).card +
      2 * boundary G Y := by
  let B := U ×ˢ T
  let D (i j : V) := B.filter fun p => x i = x p.1 ∧ x j = p.2
  let E (i : V) := (G.neighborFinset i \ Y).biUnion fun j => D i j ∪ D j i
  have hE (i : V) : (E i).card ≤ 2 * (G.neighborFinset i \ Y).card := by
    refine card_biUnion_le.trans ?_
    have h (j : V) : (D i j ∪ D j i).card ≤ 2 :=
      (card_union_le _ _).trans (Nat.add_le_add
        (one_pair x U T hinj _ _) (one_pair x U T hinj _ _))
    simpa only [sum_const, smul_eq_mul, mul_comm] using
      sum_le_sum (s := G.neighborFinset i \ Y) fun j _ => h j
  have hbound : (Y.biUnion E).card ≤ 2 * boundary G Y := by
    rw [boundary, mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun i _ => hE i)
  have hgood : B \ Y.biUnion E ⊆
      B.filter fun p => ∀ i ∈ Y, ∀ j ∈ G.neighborFinset i \ Y,
        (x i = x p.1 → x j ≠ p.2) ∧ (x i = p.2 → x j ≠ x p.1) := by
    intro p hp
    obtain ⟨hb, hn⟩ := mem_sdiff.mp hp
    refine mem_filter.mpr ⟨hb, fun i hi j hj => ?_⟩
    have he : p ∉ D i j ∪ D j i := fun hm =>
      hn (mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨j, hj, hm⟩⟩)
    exact ⟨fun h₁ h₂ => he (mem_union_left _ (mem_filter.mpr ⟨hb, h₁, h₂⟩)),
      fun h₁ h₂ => he (mem_union_right _ (mem_filter.mpr ⟨hb, h₂, h₁⟩))⟩
  rw [← card_product]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (card_le_card hgood) hbound)

end Endpoint.PaletteFloor.Attach
