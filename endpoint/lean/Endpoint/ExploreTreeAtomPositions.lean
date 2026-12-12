import Endpoint.ExploreTreeAtomGroup

/-! # User positions of a labeled discovery block

Each recorded island support and each marked singleton contributes a
disjoint set of vertices. This identifies the charges on the user set
with the sum of the separate charges on the coordinates of the label.
-/

namespace Endpoint.Explore.BlockLayout

open Finset

noncomputable section

variable {I S B V C : Type*} (G : BlockLayout I S B) {U : I → Type*}
  {P : Finset C} [DecidableEq V] (rows : ∀ i, U i → Finset V) (site : S ↪ V)

/-- All users in the atom, including those outside the entering component. -/
def positions (a : G.Atom U P) : Finset V :=
  ((G.islands a.1).attach.biUnion fun i => rows i (a.2.1 i)) ∪ (G.marked a).map site

theorem mem_positions (a : G.Atom U P) (v : V) :
    v ∈ G.positions rows site a ↔ (∃ i : ↥(G.islands a.1), v ∈ rows i (a.2.1 i)) ∨
      ∃ s ∈ G.marked a, site s = v := by
  simp only [positions, mem_union, mem_biUnion, mem_attach, true_and, mem_map]

/-- Decoding a recorded block reads the island supports and all marked
singleton sites from the original coloring. -/
theorem positions_encode {X : Type*} [DecidableEq C] (Z : ∀ i, X → U i)
    (label : S → X → C) (P : Finset C) (y : X) (b : B) :
    G.positions rows site (G.encode Z label P y b) =
      ((G.islands b).biUnion fun i => rows i (Z i y)) ∪
        ((G.sites b).filter fun s => label s y ∈ P).map site := by
  rw [positions, G.marked_encode, ← attach_biUnion (s := G.islands b)]
  rfl

variable (hdis : ∀ i j, i ≠ j → ∀ z t, Disjoint (rows i z) (rows j t))
  (hsite : ∀ i z b, ∀ s ∈ G.sites b, site s ∉ rows i z)
include hdis hsite

/-- Direct contact charges can be distributed across the coordinates
of the label. The same identity with unit charges counts the users. -/
theorem positions_sum {M : Type*} [AddCommMonoid M] (a : G.Atom U P) (L : V → M) :
    ∑ v ∈ G.positions rows site a, L v =
      (∑ i : ↥(G.islands a.1), ∑ v ∈ rows i (a.2.1 i), L v) +
        ∑ s ∈ G.marked a, L (site s) := by
  have hi : Set.PairwiseDisjoint (↑(G.islands a.1).attach : Set ↥(G.islands a.1))
      (fun i => rows i (a.2.1 i)) :=
    fun _ _ _ _ h => hdis _ _ (fun e => h (Subtype.ext e)) _ _
  have hs : Disjoint ((G.islands a.1).attach.biUnion fun i => rows i (a.2.1 i))
      ((G.marked a).map site) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hv
    obtain ⟨s, hs, rfl⟩ := mem_map.mp hw
    exact hsite _ _ _ _ (G.marked_subset a hs) h
  rw [positions, sum_union hs, sum_biUnion hi, sum_map, attach_eq_univ]

theorem positions_card (a : G.Atom U P) :
    (G.positions rows site a).card = G.users rows a := by
  simpa [users] using G.positions_sum rows site hdis hsite a (fun _ => (1 : ℕ))

/-- Distinct block identities cannot assign the same vertex to two users. -/
theorem positions_disjoint {a b : G.Atom U P} (hab : a.1 ≠ b.1) :
    Disjoint (G.positions rows site a) (G.positions rows site b) := by
  refine disjoint_left.mpr fun v ha hb => ?_
  rcases (G.mem_positions rows site a v).mp ha with ⟨i, hi⟩ | ⟨s, hs, rfl⟩
  · rcases (G.mem_positions rows site b v).mp hb with ⟨j, hj⟩ | ⟨t, ht, rfl⟩
    · have hne : i.val ≠ j.val := fun e =>
        disjoint_left.mp (G.disj_islands (Set.mem_univ _) (Set.mem_univ _) hab)
          i.property (e.symm ▸ j.property)
      exact disjoint_left.mp (hdis _ _ hne _ _) hi hj
    exact hsite _ _ _ _ (G.marked_subset b ht) hi
  rcases (G.mem_positions rows site b _).mp hb with ⟨j, hj⟩ | ⟨t, ht, e⟩
  · exact hsite _ _ _ _ (G.marked_subset a hs) hj
  obtain rfl := site.injective e
  exact disjoint_left.mp (G.disj_sites (Set.mem_univ _) (Set.mem_univ _) hab)
    (G.marked_subset a hs) (G.marked_subset b ht)

variable (D : Finset (G.Atom U P)) (hinj : Set.InjOn Sigma.fst (D : Set (G.Atom U P)))
include hinj

/-- The coordinates of distinct discovered blocks contribute disjointly. -/
theorem pairwise_positions :
    Set.PairwiseDisjoint (D : Set (G.Atom U P)) (G.positions rows site) :=
  fun _ ha _ hb h => G.positions_disjoint rows site hdis hsite (fun e => h (hinj ha hb e))

theorem sum_biUnion_positions {M : Type*} [AddCommMonoid M] (L : V → M) :
    ∑ v ∈ D.biUnion (G.positions rows site), L v =
      ∑ a ∈ D, ∑ v ∈ G.positions rows site a, L v :=
  sum_biUnion (G.pairwise_positions rows site hdis hsite D hinj)

theorem card_biUnion_positions :
    (D.biUnion (G.positions rows site)).card = ∑ a ∈ D, G.users rows a := by
  rw [card_biUnion (G.pairwise_positions rows site hdis hsite D hinj)]
  exact sum_congr rfl fun a _ => G.positions_card rows site hdis hsite a

end

end Endpoint.Explore.BlockLayout
