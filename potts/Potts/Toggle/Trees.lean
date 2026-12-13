import Potts.Toggle.Graph

/-! # The active trees after the insertion, case by case

At a state `x` whose endpoints carry the two labels of the pair (both in
`{a,b}`), the active trees of `G'` are obtained from those of `G`:

* both endpoints frozen: unchanged (`trees_frozen`);
* `u` in an active tree `X`, `v` frozen: `X` disappears (`trees_half`);
* `u, v` in one active tree `X`: `X` disappears (`trees_cycle`);
* `u ∈ X`, `v ∈ Y` in two active trees: `X`, `Y` are replaced by `X ∪ Y`
  (`trees_merge`).
-/

open Finset Endpoint.Pinning

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
  {L : V → Finset ℕ} {x : V → ℕ} {a b : ℕ}

theorem mem_trees_iff {H : SimpleGraph V} [DecidableRel H.Adj] {D : Finset V} :
    D ∈ trees H L x a b ↔ Cube.Active H L univ x a b D := Cube.mem_trees

/-- A vertex lies in at most one active tree. -/
theorem trees_unique {H : SimpleGraph V} [DecidableRel H.Adj] {D E : Finset V}
    (hD : D ∈ trees H L x a b) (hE : E ∈ trees H L x a b) {i : V} (hiD : i ∈ D)
    (hiE : i ∈ E) : D = E :=
  active_eq (mem_trees_iff.mp hD) (mem_trees_iff.mp hE) hiD hiE

/-- Away from the pair `{x u, x v}` the active trees do not change. -/
theorem trees_eq_of_not_support (h : OneEdge G G' u v)
    (hs : ¬ ((x u = a ∨ x u = b) ∧ (x v = a ∨ x v = b))) :
    trees G' L x a b = trees G L x a b := by
  ext D
  rw [mem_trees_iff, mem_trees_iff]
  exact active_iff_of_not_support h hs D

/-- A set avoiding `u` and `v` is active in `G'` iff it is active in `G`. -/
theorem mem_trees_iff_of_not_mem (h : OneEdge G G' u v) {D : Finset V} (hu : u ∉ D)
    (hv : v ∉ D) : D ∈ trees G' L x a b ↔ D ∈ trees G L x a b := by
  rw [mem_trees_iff, mem_trees_iff]
  exact active_iff_of_not_both h (fun h' => hu h'.1) (fun h' => absurd h' hu)
    (fun h' => absurd h' hv)

/-- No active tree of `G'` contains a vertex lying in no active tree of `G`. -/
theorem not_mem_trees' (h : OneEdge G G' u v) {i : V} (hi : ∀ D ∈ trees G L x a b, i ∉ D)
    {D : Finset V} (hD : D ∈ trees G' L x a b) : i ∉ D := by
  intro hiD
  obtain ⟨P, hP, hiP, _⟩ := exists_active_sub h.le (mem_trees_iff.mp hD) hiD
  exact hi P (mem_trees_iff.mpr hP) hiP

/-- An active tree of `G'` containing `u` contains `v` (the endpoints carry
labels of the pair). -/
theorem mem_of_mem_trees' (h : OneEdge G G' u v) (hv : x v = a ∨ x v = b) {D : Finset V}
    (hD : D ∈ trees G' L x a b) (hu : u ∈ D) : v ∈ D :=
  (mem_trees_iff.mp hD).2.2.2 u hu v h.adj hv

theorem trees_frozen (h : OneEdge G G' u v) (hu : ∀ D ∈ trees G L x a b, u ∉ D)
    (hv : ∀ D ∈ trees G L x a b, v ∉ D) : trees G' L x a b = trees G L x a b := by
  ext D
  constructor
  · intro hD
    exact (mem_trees_iff_of_not_mem h (not_mem_trees' h hu hD) (not_mem_trees' h hv hD)).mp hD
  · intro hD
    exact (mem_trees_iff_of_not_mem h (hu D hD) (hv D hD)).mpr hD

theorem trees_half (h : OneEdge G G' u v) (hvab : x v = a ∨ x v = b) {X : Finset V}
    (hX : X ∈ trees G L x a b) (huX : u ∈ X) (hv : ∀ D ∈ trees G L x a b, v ∉ D) :
    trees G' L x a b = (trees G L x a b).erase X := by
  ext D
  rw [mem_erase]
  constructor
  · intro hD
    have hvD := not_mem_trees' h hv hD
    have huD : u ∉ D := fun huD => hvD (mem_of_mem_trees' h hvab hD huD)
    refine ⟨fun e => huD (e ▸ huX), (mem_trees_iff_of_not_mem h huD hvD).mp hD⟩
  · rintro ⟨hDX, hD⟩
    have huD : u ∉ D := fun huD => hDX (trees_unique hD hX huD huX)
    exact (mem_trees_iff_of_not_mem h huD (hv D hD)).mpr hD

theorem trees_cycle (h : OneEdge G G' u v) (hnadj : ¬ G.Adj u v) {X : Finset V}
    (hX : X ∈ trees G L x a b) (huX : u ∈ X) (hvX : v ∈ X) :
    trees G' L x a b = (trees G L x a b).erase X := by
  have hnadj' : ¬ G.Adj v u := fun e => hnadj e.symm
  ext D
  rw [mem_erase]
  constructor
  · intro hD
    have huD := not_mem_of_cycle h hnadj (mem_trees_iff.mp hX) huX hvX (mem_trees_iff.mp hD)
    have hvD := not_mem_of_cycle h.symm hnadj' (mem_trees_iff.mp hX) hvX huX
      (mem_trees_iff.mp hD)
    exact ⟨fun e => huD (e ▸ huX), (mem_trees_iff_of_not_mem h huD hvD).mp hD⟩
  · rintro ⟨hDX, hD⟩
    have huD : u ∉ D := fun huD => hDX (trees_unique hD hX huD huX)
    have hvD : v ∉ D := fun hvD => hDX (trees_unique hD hX hvD hvX)
    exact (mem_trees_iff_of_not_mem h huD hvD).mpr hD

theorem trees_merge (h : OneEdge G G' u v) {X Y : Finset V}
    (hX : X ∈ trees G L x a b) (hY : Y ∈ trees G L x a b) (huX : u ∈ X) (hvY : v ∈ Y)
    (hXY : X ≠ Y) :
    trees G' L x a b = insert (X ∪ Y) (((trees G L x a b).erase X).erase Y) := by
  have hU : X ∪ Y ∈ trees G' L x a b := mem_trees_iff.mpr
    (active_union h (mem_trees_iff.mp hX) (mem_trees_iff.mp hY) huX hvY hXY)
  ext D
  rw [mem_insert, mem_erase, mem_erase]
  constructor
  · intro hD
    by_cases huD : u ∈ D
    · exact Or.inl (trees_unique hD hU huD (mem_union_left _ huX))
    by_cases hvD : v ∈ D
    · exact Or.inl (trees_unique hD hU hvD (mem_union_right _ hvY))
    exact Or.inr ⟨fun e => hvD (e ▸ hvY), fun e => huD (e ▸ huX),
      (mem_trees_iff_of_not_mem h huD hvD).mp hD⟩
  · rintro (rfl | ⟨hDY, hDX, hD⟩)
    · exact hU
    · have huD : u ∉ D := fun huD => hDX (trees_unique hD hX huD huX)
      have hvD : v ∉ D := fun hvD => hDY (trees_unique hD hY hvD hvY)
      exact (mem_trees_iff_of_not_mem h huD hvD).mpr hD

end

end Potts.Toggle
