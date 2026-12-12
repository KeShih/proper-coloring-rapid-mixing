import Endpoint.ExploreTreeAtomGraph
import Endpoint.ExploreTreeAtomSites
import Endpoint.ExploreTreeAtomMoments

/-! # Superblocks and individual singleton blocks

The left part of the index type groups each island with its satellites.
The right part contains a distinct identity for every remaining core
singleton. In particular no extra unused block identities are needed.
-/

namespace Endpoint.Explore.BlockLayout

open Finset

noncomputable section

variable {I V : Type*} (Y T : I → Finset V) (O : Finset V)
  (hT : Set.PairwiseDisjoint Set.univ T) (hTO : ∀ i, Disjoint (T i) O)

/-- A superblock index contains the whole island even if the entering
user is a satellite. -/
def ofSatellites : BlockLayout I V (I ⊕ ↥O) where
  islands := Sum.elim (fun i => {i}) (fun _ => ∅)
  sites := Sum.elim T (fun s => {s.val})
  disj_islands := by
    rintro (i | s) _ (j | t) _ hn
    · exact disjoint_singleton.mpr fun e => hn (congrArg Sum.inl e)
    all_goals simp [Function.onFun]
  disj_sites := by
    rintro (i | s) _ (j | t) _ hn
    · exact hT (Set.mem_univ i) (Set.mem_univ j) fun e => hn (congrArg Sum.inl e)
    · exact (hTO i).mono_right (singleton_subset_iff.mpr t.property)
    · exact (hTO j).symm.mono_left (singleton_subset_iff.mpr s.property)
    exact disjoint_singleton.mpr fun e => hn (congrArg Sum.inr (Subtype.ext e))

theorem ofSatellites_card (b : I ⊕ ↥O) :
    ((ofSatellites T O hT hTO).islands b).card ≤ 1 := by
  cases b <;> simp [ofSatellites]

variable [DecidableEq V]

@[simp] theorem ofSatellites_inl (i : I) :
    (ofSatellites T O hT hTO).region Y (.inl i) = Y i ∪ T i := by
  simp [region, ofSatellites]

@[simp] theorem ofSatellites_inr (s : ↥O) :
    (ofSatellites T O hT hTO).region Y (.inr s) = {s.val} := by
  simp [region, ofSatellites]

theorem ofSatellites_disjoint (hY : Set.PairwiseDisjoint Set.univ Y)
    (hYT : ∀ i j, Disjoint (Y i) (T j)) (hYO : ∀ i, Disjoint (Y i) O) :
    Set.PairwiseDisjoint Set.univ ((ofSatellites T O hT hTO).region Y) := by
  rintro (i | s) _ (j | t) _ hn <;> unfold Function.onFun
  · rw [ofSatellites_inl, ofSatellites_inl]
    have hne : i ≠ j := fun e => hn (congrArg Sum.inl e)
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hY (Set.mem_univ _) (Set.mem_univ _) hne, hYT i j⟩,
        disjoint_union_right.mpr ⟨(hYT j i).symm, hT (Set.mem_univ _) (Set.mem_univ _) hne⟩⟩
  · rw [ofSatellites_inl, ofSatellites_inr]
    exact (disjoint_union_left.mpr ⟨hYO i, hTO i⟩).mono_right (singleton_subset_iff.mpr t.property)
  · rw [ofSatellites_inr, ofSatellites_inl]
    exact (disjoint_union_left.mpr ⟨hYO j, hTO j⟩).symm.mono_left (singleton_subset_iff.mpr s.property)
  rw [ofSatellites_inr, ofSatellites_inr]
  exact disjoint_singleton.mpr fun e => hn (congrArg Sum.inr (Subtype.ext e))

variable [Fintype I]

def satelliteCore : Finset V := univ.biUnion Y ∪ univ.biUnion T ∪ O

theorem ofSatellites_region_sub (b : I ⊕ ↥O) :
    (ofSatellites T O hT hTO).region Y b ⊆ satelliteCore Y T O := by
  cases b with
  | inl i =>
    rw [ofSatellites_inl]
    exact (union_subset_union (subset_biUnion_of_mem Y (mem_univ i))
      (subset_biUnion_of_mem T (mem_univ i))).trans subset_union_left
  | inr s =>
    rw [ofSatellites_inr]
    exact (singleton_subset_iff.mpr s.property).trans subset_union_right

theorem ofSatellites_cover (v : V) (hv : v ∈ satelliteCore Y T O) :
    ∃ b, v ∈ (ofSatellites T O hT hTO).region Y b := by
  rcases mem_union.mp hv with h | h
  · rcases mem_union.mp h with hy | ht
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
      exact ⟨.inl i, by rw [ofSatellites_inl]; exact mem_union_left _ hi⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    exact ⟨.inl i, by rw [ofSatellites_inl]; exact mem_union_right _ hi⟩
  exact ⟨.inr ⟨v,h⟩, by simp⟩

end

end Endpoint.Explore.BlockLayout
