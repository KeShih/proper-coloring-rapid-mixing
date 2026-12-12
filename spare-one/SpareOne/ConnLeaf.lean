import Endpoint.Tree
import Endpoint.Leaf

/-! # Adding one leaf to a tree of changed sites -/

open Finset

namespace SpareOne

/-- A new vertex with a unique neighbor in the old induced tree is a leaf
of the enlarged induced tree. -/
lemma tree_insert_leaf {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Finset V} {v i : V}
    (ht : (G.induce (↑B : Set V)).IsTree) (hv : v ∉ B) (hi : i ∈ B)
    (ha : G.Adj v i) (hu : ∀ j ∈ B, G.Adj v j → j = i) :
    (G.induce (↑(insert v B) : Set V)).IsTree := by
  have huniq : ∃! j : ↥(insert v B), G.Adj v j.val := by
    refine ⟨⟨i, mem_insert_of_mem hi⟩, ha, fun j hj => Subtype.ext ?_⟩
    exact hu j.val ((mem_insert.mp j.property).resolve_left hj.ne.symm) hj
  rw [Endpoint.Palette.Leaf.tree_erase (mem_insert_self v B) huniq,
    erase_insert hv]
  exact ht

end SpareOne
