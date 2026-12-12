import SpareOne.Edge

/-! # Adding the edges of a finite graph one at a time -/

open SimpleGraph Finset

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

private theorem edge_sequence_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) :
    ∃ (F : ℕ → SimpleGraph V) (x y : ℕ → V),
      F 0 = ⊥ ∧ F E.card = fromEdgeSet ↑E ∧ (∀ i, F i ≤ G) ∧
        ∀ i < E.card, EdgeStep (F i) (F (i + 1)) (x i) (y i) ∧ ¬(F i).Adj (x i) (y i) := by
  induction E using Finset.induction_on with
  | empty =>
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨fun _ => ⊥, fun _ => v, fun _ => v, rfl, by simp, fun _ => bot_le,
        fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | @insert e E he ih =>
      induction e using Sym2.ind with
      | h a b =>
        have hab : G.Adj a b := mem_edgeFinset.mp (hE (mem_insert_self _ _))
        obtain ⟨F, x, y, h0, hlast, hle, hstep⟩ := ih (Subset.trans (subset_insert _ _) hE)
        let H : SimpleGraph V := fromEdgeSet ↑(insert s(a,b) E)
        have hsub : H ≤ G := by
          intro u v huv
          exact mem_edgeFinset.mp (hE ((fromEdgeSet_adj _).mp huv).1)
        have hnew : EdgeStep (F E.card) H a b := by
          rw [hlast]
          refine ⟨?_, (fromEdgeSet_adj _).mpr ⟨mem_insert_self _ _, hab.ne⟩, ?_⟩
          · intro u v huv
            obtain ⟨huv, hne⟩ := (fromEdgeSet_adj _).mp huv
            exact (fromEdgeSet_adj _).mpr ⟨mem_insert_of_mem huv, hne⟩
          · intro u v huv
            obtain ⟨huv, hne⟩ := (fromEdgeSet_adj _).mp huv
            rcases mem_insert.mp huv with h | h
            · exact Or.inr (Sym2.eq_iff.mp h)
            · exact Or.inl ((fromEdgeSet_adj _).mpr ⟨h, hne⟩)
        have hfresh : ¬(F E.card).Adj a b := by
          rw [hlast, fromEdgeSet_adj]
          exact fun h => he h.1
        rw [card_insert_of_notMem he]
        refine ⟨fun i => if i ≤ E.card then F i else H,
          fun i => if i < E.card then x i else a,
          fun i => if i < E.card then y i else b,
          by simpa using h0, by simp [H], ?_, ?_⟩
        · intro i
          dsimp only
          split
          · exact hle i
          · exact hsub
        · intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
          · simpa only [if_pos h.le, if_pos (Nat.succ_le_of_lt h), if_pos h] using hstep i h
          · simpa using And.intro hnew hfresh

/-- The edge filtration from the empty graph to the prescribed graph. Every
intermediate graph is a subgraph of the target, even beyond the last step. -/
theorem edge_sequence_strict (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (F : ℕ → SimpleGraph V) (x y : ℕ → V),
      F 0 = ⊥ ∧ F G.edgeFinset.card = G ∧ (∀ i, F i ≤ G) ∧
        ∀ i < G.edgeFinset.card, EdgeStep (F i) (F (i + 1)) (x i) (y i) ∧ ¬(F i).Adj (x i) (y i) := by
  simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using
    edge_sequence_aux G G.edgeFinset (Subset.refl _)

/-- The filtration with just the data needed for the counting argument. -/
theorem edge_sequence (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (F : ℕ → SimpleGraph V) (x y : ℕ → V),
      F 0 = ⊥ ∧ F G.edgeFinset.card = G ∧ (∀ i, F i ≤ G) ∧
        ∀ i < G.edgeFinset.card, EdgeStep (F i) (F (i + 1)) (x i) (y i) := by
  obtain ⟨F, x, y, h0, hlast, hle, hstep⟩ := edge_sequence_strict G
  exact ⟨F, x, y, h0, hlast, hle, fun i hi => (hstep i hi).1⟩

end SpareOne
