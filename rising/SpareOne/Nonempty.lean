import ColoringFiveQuarters.Defs

/-! # Greedy coloring with one spare color -/

open Finset ColoringFiveQuarters

namespace SpareOne

/-- Color any subset by successive insertions. Colors outside the subset are
arbitrary and can only decrease the set of available choices for the next step. -/
theorem nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
    (hL : ∀ i, G.degree i + 1 ≤ (L i).card) : (Ω G L).Nonempty := by
  have greedy (S : Finset V) :
      ∃ x : V → ℕ, (∀ i ∈ S, x i ∈ L i) ∧
        (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → x i ≠ x j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert v S _ ih =>
      obtain ⟨x, hx, hp⟩ := ih
      have hpos : 0 < (avail G L x v).card :=
        lt_of_lt_of_le (Nat.sub_pos_of_lt (hL v)) (availCard_ge_sub_degree G L x v)
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      obtain ⟨hm, hn⟩ := mem_filter.mp hc
      refine ⟨Function.update x v c, ?_, ?_⟩
      · intro i hi
        by_cases h : i = v
        · simpa [h] using hm
        · rw [Function.update_of_ne h]
          exact hx i ((mem_insert.mp hi).resolve_left h)
      · intro i hi j hj hij
        by_cases h : i = v
        · subst i
          rw [Function.update_self, Function.update_of_ne (G.ne_of_adj hij).symm]
          exact (hn j hij).symm
        rw [Function.update_of_ne h]
        by_cases h' : j = v
        · subst j
          rw [Function.update_self]
          exact hn i hij.symm
        rw [Function.update_of_ne h']
        exact hp i ((mem_insert.mp hi).resolve_left h) j ((mem_insert.mp hj).resolve_left h') hij
  obtain ⟨x, hx, hp⟩ := greedy univ
  exact ⟨x, (mem_Ω_iff G L x).mpr ⟨fun i => hx i (mem_univ i),
    fun i j => hp i (mem_univ i) j (mem_univ j)⟩⟩

end SpareOne
