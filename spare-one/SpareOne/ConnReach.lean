import SpareOne.Connectivity

/-! # Paths of legal single-component inversions -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace SpareOne

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
  {s : Finset V} {σ x y : V → C}

/-- The tree-flip graph in every pinned fiber is connected. The endpoints of
each step lie in that fiber and its changed set induces a tree. -/
theorem reachable_on_pinned (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hx : x ∈ pinned G L s σ) (hy : y ∈ pinned G L s σ) :
    Relation.ReflTransGen (fun u w => (u,w) ∈ inversions G L s σ) x y := by
  classical
  let R := fun u w => (u,w) ∈ inversions G L s σ
  let f (u : V → C) : ℝ := if Relation.ReflTransGen R x u then 1 else 0
  have hf : ∀ e ∈ inversions G L s σ, f e.1 = f e.2 := by
    rintro ⟨u,w⟩ h
    have hiff : Relation.ReflTransGen R x u ↔ Relation.ReflTransGen R x w :=
      ⟨fun h' => h'.tail h, fun h' => h'.tail (swap_inversion h)⟩
    simp only [f, hiff]
  have he := constant_on_pinned hL f hf hx hy
  change Relation.ReflTransGen R x y
  by_contra h
  simp [f, Relation.ReflTransGen.refl, h] at he

/-- Any two proper list colorings with one spare color are connected by
whole tree flips through proper list colorings. -/
theorem reachable_on_colorings (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) :
    Relation.ReflTransGen (fun u w => u ∈ Ω G L ∧ w ∈ Ω G L ∧ TreeFlip G univ u w) x y := by
  have toPin {z} (hz : z ∈ Ω G L) : z ∈ pinned G L univ x :=
    mem_filter.mpr ⟨hz, fun i hi => (hi (mem_univ i)).elim⟩
  have h := reachable_on_pinned hL (toPin hx) (toPin hy)
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨⟨hu, hw⟩, hflip⟩ := mem_inversions.mp hstep
    exact (ih (mem_filter.mp hu).1).tail ⟨(mem_filter.mp hu).1, (mem_filter.mp hw).1, hflip⟩

end SpareOne
