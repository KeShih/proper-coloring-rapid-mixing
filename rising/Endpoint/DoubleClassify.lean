import Endpoint.DoubleLeafMix

/-! # Selecting the comparison graph from an actual coloring -/

open Finset ColoringFiveQuarters

namespace Endpoint.Multi

variable {V : Type*} [DecidableEq V] [Fintype V] {M : Multi V} {v : V}
  {x y : {i : V // i ≠ v}} {p : Finset ℕ} {L : V → Finset ℕ}

local notation "Y" => {i : V // i ≠ v}
local notation "X" => {s // s ∈ Ω (support M) L}

/-- Restriction of the coloring to the deletion graph. -/
def offCenter (v : V) (s : X) : ↥(Ω (M.delete v).support (fun i => L i.val)) :=
  ⟨fun i => s.val i.val, (mem_Ω_iff ..).mpr
    (M.proper_delete v ((mem_Ω_iff ..).mp s.property))⟩

theorem TwoNeighbors.same_color (hn : M.TwoNeighbors v x y) (hp : p.card = 2) (s : X)
    (hv : s.val v ∈ p) (hx : s.val x.val ∈ p) (hy : s.val y.val ∈ p) :
    s.val x.val = s.val y.val := by
  have hf := ((mem_Ω_iff ..).mp s.property).2
  have hnx := hf _ _ ((hn.adj x.val).mpr (.inl rfl))
  have hny := hf _ _ ((hn.adj y.val).mpr (.inr rfl))
  have hle : (p.erase (s.val v)).card ≤ 1 := by rw [card_erase_of_mem hv, hp]
  exact card_le_one.mp hle _ (mem_erase.mpr ⟨hnx.symm, hx⟩)
    _ (mem_erase.mpr ⟨hny.symm, hy⟩)

/-- If the center and both endpoints have colors in the pair, properness
gives an equal-endpoint coloring and rules out a loop at contraction. -/
theorem TwoNeighbors.joined (hn : M.TwoNeighbors v x y) (hp : p.card = 2) (s : X)
    (hv : s.val v ∈ p) (hx : s.val x.val ∈ p) (hy : s.val y.val ∈ p) :
    ∃ hxy, ∃ u, joinedMatch v hn.ne hxy L p s u := by
  let u := offCenter v s
  have hcolor : u.val x = u.val y := hn.same_color hp s hv hx hy
  have hu := (mem_Ω_iff ..).mp u.property
  have hxy : ¬ (M.delete v).support.Adj x y := fun ha => hu.2 x y ha hcolor
  let E := (M.delete v).contractEquiv hn.ne hxy (L ∘ Subtype.val)
  let r := E.symm ⟨u.val, hu, hcolor⟩
  have hr : r.val ∘ merge hn.ne = u.val :=
    congrArg Subtype.val (E.apply_symm_apply ⟨u.val, hu, hcolor⟩)
  refine ⟨hxy, ⟨r.val, (mem_Ω_iff ..).mpr r.property⟩, fun i => (congrFun hr i).symm, hv, ?_⟩
  have he : r.val ⟨x, hn.ne⟩ = s.val x.val := by
    simpa [Function.comp_def, u, offCenter] using congrFun hr x
  exact he.symm ▸ hx

/-- Decide the comparison from the location of the two selected colors
on the path. The three right alternatives are two leaf lifts and a contraction. -/
theorem TwoNeighbors.pair_cases (hn : M.TwoNeighbors v x y) (hp : p.card = 2) (s : X) :
    Passive M v L (fun i => L i.val) p s.val (offCenter v s).val ∨
      LeafMatch M v x p s.val (offCenter v s).val ∨
      LeafMatch M v y p s.val (offCenter v s).val ∨
      ∃ hxy, ∃ u, joinedMatch v hn.ne hxy L p s u := by
  by_cases hv : s.val v ∈ p
  case neg => exact .inl (passive_outside (fun _ => rfl) hv)
  by_cases hx : s.val x.val ∈ p
  · by_cases hy : s.val y.val ∈ p
    · exact .inr (.inr (.inr (hn.joined hp s hv hx hy)))
    · exact .inr (.inl (hn.leafMatch (fun _ => rfl) hv hx hy))
  by_cases hy : s.val y.val ∈ p
  · exact .inr (.inr (.inl (hn.symm.leafMatch (fun _ => rfl) hv hy hx)))
  · refine .inl (passive_isolated (fun _ => rfl) ?_)
    intro j hj
    rcases (hn.adj j).mp hj with hj | hj
    · rw [hj]; exact hx
    · rw [hj]; exact hy

/-- The deletion coloring is still proper when the double neighbor is pinned
to its actual color. -/
def pinNeighbor (v : V) (x : {i : V // i ≠ v}) (s : X) :
    ↥(Ω (M.delete v).support (Function.update (fun i => L i.val) x {s.val x.val})) := by
  have hu := (mem_Ω_iff ..).mp (offCenter v s).property
  refine ⟨(offCenter v s).val, (mem_Ω_iff ..).mpr ⟨?_, hu.2⟩⟩
  intro i
  by_cases hi : i = x
  · simp [hi, offCenter]
  · rw [Function.update_of_ne hi]
    exact hu.1 i

theorem ParallelNeighbor.pair_cases (hn : M.ParallelNeighbor v x) (hp : p.card = 2) (s : X) :
    Passive M v L (fun i => L i.val) p s.val (offCenter v s).val ∨
    Passive M v L (Function.update (fun i => L i.val) x {s.val x.val}) p
      s.val (pinNeighbor v x s).val := by
  by_cases hv : s.val v ∈ p
  · exact .inr (passive_parallel hn hp (fun _ => rfl) hv _)
  · exact .inl (passive_outside (fun _ => rfl) hv)

end Endpoint.Multi
