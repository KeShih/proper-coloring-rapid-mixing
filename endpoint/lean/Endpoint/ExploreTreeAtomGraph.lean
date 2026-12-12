import Endpoint.ExploreTreeAtomActive
import Endpoint.ExploreTreeGeometryFinal

/-! # From a coloring to the active search on the graph

A layout groups island rows with the assigned satellite sites. A separate
singleton block has an empty island part. The graph tests use the actual
vertex set of each block, independently of its current user labels.
-/

namespace Endpoint.Explore.BlockLayout

open Finset

noncomputable section

variable {I B V C X : Type*} {U : I → Type*} [DecidableEq V]
  (G : BlockLayout I V B) (q : ℕ) (P : Finset C) (Y : I → Finset V)
  (rows : ∀ i, U i → Finset V) (core : Finset V) (ξ Q : ℝ) (hQ : 1 ≤ Q)

/-- All vertices of a block, including nonusers of the two colors. -/
def region (b : B) : Finset V := (G.islands b).biUnion Y ∪ G.sites b

/-- The alphabet allows all labels, but a coloring activates exactly
one labeled atom at each block. -/
def graph : GraphTests V (G.Atom U P) q where
  core := core
  block a := G.region Y a.1
  island a := (G.islands a.1).biUnion Y
  users := G.positions rows (Function.Embedding.refl V)
  ξ := ξ
  Q := Q
  hQ := hQ

theorem positions_sub_region (hrows : ∀ i z, rows i z ⊆ Y i) (a : G.Atom U P) :
    G.positions rows (Function.Embedding.refl V) a ⊆ G.region Y a.1 := by
  intro v hv
  rcases (G.mem_positions rows _ a v).mp hv with ⟨i, hi⟩ | ⟨s, hs, rfl⟩
  · exact mem_union_left _ (mem_biUnion.mpr ⟨i, i.property, hrows _ _ hi⟩)
  exact mem_union_right _ (G.marked_subset _ hs)

variable [Fintype B] [DecidableEq C]

theorem graph_valid (hcore : ∀ b, G.region Y b ⊆ core)
    (hreg : Set.PairwiseDisjoint Set.univ (G.region Y))
    (hrows : ∀ i z, rows i z ⊆ Y i)
    (Z : ∀ i, X → U i) (label : V → X → C) (x : X) :
    (G.graph q P Y rows core ξ Q hQ).Valid (G.active Z label P x) where
  block_core a _ := hcore a.1
  users_sub a _ := G.positions_sub_region P Y rows hrows a
  island_sub _ _ := subset_union_left
  disj := fun _ ha _ hb hab => hreg (Set.mem_univ _) (Set.mem_univ _)
    (fun e => hab (G.active_injOn x ha hb e))

/-- A marked user in the core gives an active root. This includes
an entrance through a satellite of an island with empty support. -/
theorem graph_root (Z : ∀ i, X → U i) (label : V → X → C) (x : X)
    (hcover : ∀ v ∈ core, ∃ b, v ∈ G.region Y b)
    (huser : ∀ i v, v ∈ Y i → label v x ∈ P → v ∈ rows i (Z i x))
    {v : V} (hv : v ∈ core) (hmark : label v x ∈ P) :
    ∃ a ∈ G.active Z label P x, v ∈ (G.graph q P Y rows core ξ Q hQ).users a := by
  obtain ⟨b, hb⟩ := hcover v hv
  refine ⟨G.encode Z label P x b, (G.mem_active _ _).mpr rfl, ?_⟩
  change v ∈ G.positions rows (Function.Embedding.refl V) (G.encode Z label P x b)
  rw [G.mem_positions]
  rcases mem_union.mp hb with hi | hs
  · obtain ⟨i, hi, hy⟩ := mem_biUnion.mp hi
    exact .inl ⟨⟨i, hi⟩, huser i v hy hmark⟩
  exact .inr ⟨v, by rw [marked_encode]; exact mem_filter.mpr ⟨hs, hmark⟩, rfl⟩

/-- The original core users are recovered from all active atoms. -/
theorem graph_users (Z : ∀ i, X → U i) (label : V → X → C) (x : X)
    (hcore : ∀ b, G.region Y b ⊆ core)
    (hcover : ∀ v ∈ core, ∃ b, v ∈ G.region Y b)
    (hrows : ∀ i z, rows i z ⊆ Y i)
    (huser : ∀ i v, v ∈ rows i (Z i x) ↔ v ∈ Y i ∧ label v x ∈ P) :
    (G.active Z label P x).biUnion (G.graph q P Y rows core ξ Q hQ).users =
      core.filter fun v => label v x ∈ P := by
  ext v
  rw [mem_biUnion, mem_filter]
  constructor
  · rintro ⟨a, ha, hv⟩
    refine ⟨hcore a.1 (G.positions_sub_region P Y rows hrows a hv), ?_⟩
    have he := (G.mem_active _ _).mp ha
    rw [← he] at hv
    rcases (G.mem_positions rows _ _ _).mp hv with ⟨i, hi⟩ | ⟨s, hs, rfl⟩
    · exact ((huser i v).mp hi).2
    rw [marked_encode] at hs
    exact (mem_filter.mp hs).2
  exact fun hv => G.graph_root q P Y rows core ξ Q hQ Z label x hcover
    (fun i v h hp => (huser _ _).mpr ⟨h,hp⟩) hv.1 hv.2

end

end Endpoint.Explore.BlockLayout
