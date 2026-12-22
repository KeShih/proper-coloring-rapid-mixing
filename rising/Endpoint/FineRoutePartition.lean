import Endpoint.External.FineGeometry
import Endpoint.External.BlockScales

/-! # Covering blocks for the routes at a fine scale

The route uses the original islands and moves each leftover site separately.
Indexing their disjoint sum preserves the island labels through compression.
-/

open Finset
noncomputable section
namespace Endpoint.External.Fine.Setting

variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (F : Setting G q)

local notation "I" => (Fin F.N ⊕ {s // s ∈ F.S})

private def piece : I → Finset W
  | .inl i => F.Y i
  | .inr s => {s.val}

private theorem piece_disjoint (u v : I) (hne : u ≠ v) :
    Disjoint (F.piece u) (F.piece v) := by
  rcases u with i | s <;> rcases v with k | t
  · exact F.disjoint i k (fun h => hne (congrArg Sum.inl h))
  · exact (F.singles i).mono_right (singleton_subset_iff.mpr t.property)
  · exact (F.singles k).symm.mono_left (singleton_subset_iff.mpr s.property)
  · exact disjoint_singleton.mpr fun h => hne (congrArg Sum.inr (Subtype.ext h))

private theorem piece_shape (u : I) :
    (∃ v, F.piece u = {v}) ∨ DenseBlock G q (F.piece u) := by
  rcases u with i | s
  · exact Or.inr (F.dense i)
  · exact Or.inl ⟨s.val, rfl⟩

def routePartition : BlockPartition G q where
  blocks := Fintype.card I
  part b := F.piece ((Fintype.equivFin I).symm b)
  disjoint _ _ h := F.piece_disjoint _ _ ((Fintype.equivFin I).symm.injective.ne h)
  shape _ := F.piece_shape _

def islandIndex : Fin F.N ↪ Fin F.routePartition.blocks where
  toFun i := Fintype.equivFin I (.inl i)
  inj' _ _ h := Sum.inl.inj ((Fintype.equivFin I).injective h)

def singleIndex : ↥F.S ↪ Fin F.routePartition.blocks where
  toFun s := Fintype.equivFin I (.inr s)
  inj' _ _ h := Sum.inr.inj ((Fintype.equivFin I).injective h)

@[simp] theorem part_islandIndex (i : Fin F.N) :
    F.routePartition.part (F.islandIndex i) = F.Y i := by
  change F.piece ((Fintype.equivFin I).symm (Fintype.equivFin I (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem part_singleIndex (s : ↥F.S) :
    F.routePartition.part (F.singleIndex s) = {s.val} := by
  change F.piece ((Fintype.equivFin I).symm (Fintype.equivFin I (.inr s))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem route_covers : F.routePartition.Covers := by
  intro v
  rcases F.cover v with h | ⟨i, hi⟩
  · exact ⟨F.singleIndex ⟨v, h⟩, by rw [F.part_singleIndex]; exact mem_singleton_self _⟩
  · exact ⟨F.islandIndex i, by rw [F.part_islandIndex]; exact hi⟩

/-- An index for the inactive steps, including when there are no islands. -/
def baseBlock [Nonempty W] : Fin F.routePartition.blocks :=
  (F.route_covers (Classical.arbitrary W)).choose

end Endpoint.External.Fine.Setting
