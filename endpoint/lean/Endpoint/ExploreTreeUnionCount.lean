import ColoringFiveQuarters.Defs

/-! # Counting the possible exceptional sets in a discovery search -/

namespace Endpoint.Explore

/-- Enumerate the vertices of each exceptional set in at most k slots.
The unused slots are filled with the extra symbol `none`. -/
theorem exception_count (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card {s : Finset V // s.card ≤ k} ≤ (Fintype.card V + 1)^k := by
  let encode (s : {s : Finset V // s.card ≤ k}) (i : Fin k) : Option V :=
    if hi : i.val < s.val.card then some (s.val.equivFin.symm ⟨i.val,hi⟩).val else none
  have recover (s : {s : Finset V // s.card ≤ k}) (v : V) :
      v ∈ s.val ↔ ∃ i, encode s i = some v := by
    constructor
    · intro hv
      let j := s.val.equivFin ⟨v,hv⟩
      refine ⟨j.castLE s.property, ?_⟩
      change (if hi : j.val < s.val.card then
        some (s.val.equivFin.symm ⟨j.val,hi⟩).val else none) = some v
      rw [dif_pos j.isLt]
      simp [j]
    · rintro ⟨i,hi⟩
      unfold encode at hi
      split at hi
      · rename_i h
        rw [← Option.some.inj hi]
        exact (s.val.equivFin.symm ⟨i.val,h⟩).property
      · contradiction
  have inj : Function.Injective encode := by
    intro s t h
    apply Subtype.ext
    ext v
    rw [recover s, recover t, h]
  simpa only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using
    Fintype.card_le_of_injective encode inj

end Endpoint.Explore
