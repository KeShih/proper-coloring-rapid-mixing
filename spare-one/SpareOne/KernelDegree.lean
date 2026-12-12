import Endpoint.Tree

/-! # Number of legal tree flips from a coloring -/

open Finset Endpoint.Pinning ColoringFiveQuarters
open scoped Classical

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Legal colorings reachable by one active tree flip. -/
noncomputable def treeNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (x : V → ℕ) : Finset (V → ℕ) :=
  (Ω G L).filter (fun y => TreeFlip G univ x y)

/-- A changed vertex and its target color determine the entire flip. -/
theorem card_treeNeighbors_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (q : ℕ) (hs : ∀ i, L i ⊆ range q)
    {x : V → ℕ} (hx : x ∈ Ω G L) :
    (treeNeighbors G L x).card ≤ Fintype.card V * q := by
  let A (i : V) := (treeNeighbors G L x).filter fun y => x i ≠ y i
  have cover : treeNeighbors G L x ⊆ univ.biUnion A := by
    intro y hy
    obtain ⟨⟨i, hi⟩⟩ := (mem_filter.mp hy).2.1.connected.nonempty
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hy, (mem_filter.mp hi).2⟩⟩
  have pin {y : V → ℕ} (hy : y ∈ Ω G L) : y ∈ pinned G L univ x :=
    mem_filter.mpr ⟨hy, fun i hi => (hi (mem_univ i)).elim⟩
  have bound (i : V) : (A i).card ≤ q := by
    rw [← card_range q]
    refine card_le_card_of_injOn (fun y => y i) ?_ ?_
    · intro y hy
      exact hs i (((mem_Ω_iff G L y).mp (mem_filter.mp (mem_filter.mp hy).1).1).1 i)
    · intro y hy z hz he
      obtain ⟨hy, hne⟩ := mem_filter.mp hy
      obtain ⟨hy, hxy⟩ := mem_filter.mp hy
      obtain ⟨hz, hxz⟩ := mem_filter.mp (mem_filter.mp hz).1
      exact treeFlip_unique (pin hx) (pin hy) (pin hz) hxy hxz (mem_univ i) hne he
  calc
    _ ≤ (univ.biUnion A).card := card_le_card cover
    _ ≤ ∑ i, (A i).card := card_biUnion_le
    _ ≤ ∑ _ : V, q := sum_le_sum fun i _ => bound i
    _ = Fintype.card V * q := by simp

end SpareOne
