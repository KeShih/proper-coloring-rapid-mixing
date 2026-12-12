import Endpoint.Tree

/-! # Available colors at the vertex to be restored -/

open Finset

namespace SpareOne

/-- The color is on the list and is unused on the retained neighbors. -/
def FreeAt {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) (B : Finset V)
    (x : V → C) (v : V) (a : C) : Prop :=
  a ∈ L v ∧ ∀ i ∈ B, G.Adj v i → x i ≠ a

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {v : V} {x : V → C} {B : Finset V} {a : C}

omit [DecidableEq V] in
/-- A color survives after excluding the colors used on the retained neighbors. -/
theorem exists_freeAt (hL : G.degree v + 1 ≤ (L v).card) (B : Finset V) (x : V → C) :
    ∃ a, FreeAt G L B x v a := by
  have hs : ((G.neighborFinset v).image x).card < (L v).card :=
    lt_of_le_of_lt card_image_le (by rw [G.card_neighborFinset_eq_degree]; exact hL)
  obtain ⟨a, ha, hn⟩ := exists_mem_notMem_of_card_lt_card hs
  exact ⟨a, ha, fun i _ hi he => hn (mem_image.mpr ⟨i, (G.mem_neighborFinset v i).mpr hi, he⟩)⟩

/-- Uniqueness exhausts the cardinality bound, so each retained neighbor
contributes a different color to the list. -/
theorem freeAt_unique (hL : G.degree v + 1 ≤ (L v).card) (ha : FreeAt G L B x v a)
    (hu : ∀ c, FreeAt G L B x v c → c = a) :
    (∀ i ∈ B, G.Adj v i → x i ∈ L v) ∧
    (∀ i ∈ B, G.Adj v i → ∀ j ∈ B, G.Adj v j → x i = x j → i = j) := by
  let S := G.neighborFinset v ∩ B
  have mem (i : V) : i ∈ S ↔ G.Adj v i ∧ i ∈ B := by
    simp [S]
  have sub : (L v).erase a ⊆ S.image x := by
    intro c hc
    obtain ⟨hne, hmem⟩ := mem_erase.mp hc
    by_contra hit
    exact hne (hu c ⟨hmem, fun i hi had he =>
      hit (mem_image.mpr ⟨i, (mem i).mpr ⟨had, hi⟩, he⟩)⟩)
  have size : S.card ≤ ((L v).erase a).card := by
    apply (card_le_card (show S ⊆ G.neighborFinset v from inter_subset_left)).trans
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem ha.1]
    omega
  have surj := eq_of_subset_of_card_le sub (card_image_le.trans size)
  have inj : Set.InjOn x ↑S :=
    card_image_iff.mp (le_antisymm card_image_le (size.trans (card_le_card sub)))
  constructor
  · intro i hi had
    have hit : x i ∈ S.image x := mem_image.mpr ⟨i, (mem i).mpr ⟨had, hi⟩, rfl⟩
    rw [← surj] at hit
    exact (mem_erase.mp hit).2
  · intro i hi had j hj had' he
    exact inj ((mem i).mpr ⟨had, hi⟩) ((mem j).mpr ⟨had', hj⟩) he

end SpareOne
