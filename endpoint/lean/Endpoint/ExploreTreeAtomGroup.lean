import Endpoint.ExploreTreeAtom

/-! # Canonical supports of superblocks

An island and its satellites form one discovery block, whereas the
joint support bound still assigns separate factors to the island and
each satellite user. A singleton block has no island factor.
-/

namespace Endpoint.Explore

open Finset
open scoped Classical

noncomputable section

/-- A grouping of islands and singleton sites into disjoint core blocks.
Unassigned sites may be tested later as exterior sites. -/
structure BlockLayout (I S B : Type*) where
  islands : B → Finset I
  sites : B → Finset S
  disj_islands : Set.PairwiseDisjoint Set.univ islands
  disj_sites : Set.PairwiseDisjoint Set.univ sites

namespace BlockLayout

variable {I S B C X V : Type*} (G : BlockLayout I S B)

/-- Keep every full island label. At a singleton only a user is labeled. -/
abbrev Shape (U : I → Type*) (P : Finset C) (b : B) :=
  ((i : ↥(G.islands b)) → U i) × (↥(G.sites b) → Option ↥P)

/-- A block identity and its labeled support. -/
abbrev Atom (U : I → Type*) (P : Finset C) := Σ b, G.Shape U P b

variable {U : I → Type*} {P : Finset C}

/-- Singleton users recorded in an atom. -/
def marked (a : G.Atom U P) : Finset S :=
  (G.sites a.1).attach.filter (fun s => (a.2.2 s).isSome) |>.map (Function.Embedding.subtype _)

/-- The number of users in a discovery block. -/
def users (rows : ∀ i, U i → Finset V) (a : G.Atom U P) : ℕ :=
  (∑ i : ↥(G.islands a.1), (rows i (a.2.1 i)).card) + (G.marked a).card

/-- The product price drops all singleton absence tests. -/
def weight (w : ∀ i, U i → ℝ) (p : S → ℝ) (a : G.Atom U P) : ℝ :=
  (∏ i : ↥(G.islands a.1), w i (a.2.1 i)) *
    ∏ s : ↥(G.sites a.1), if (a.2.2 s).isSome then p s else 1

theorem weight_nonneg {w : ∀ i, U i → ℝ} {p : S → ℝ}
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s) (a : G.Atom U P) :
    0 ≤ G.weight w p a := by
  refine mul_nonneg (prod_nonneg fun i _ => hw i _) (prod_nonneg fun s _ => ?_)
  split
  · exact hp s
  exact zero_le_one

theorem marked_subset (a : G.Atom U P) : G.marked a ⊆ G.sites a.1 := by
  intro s hs
  obtain ⟨t, _, rfl⟩ := mem_map.mp hs
  exact t.property

theorem mem_marked (a : G.Atom U P) (s : ↥(G.sites a.1)) :
    s.val ∈ G.marked a ↔ (a.2.2 s).isSome := by
  constructor
  · intro hs
    obtain ⟨t, ht, he⟩ := mem_map.mp hs
    obtain rfl : t = s := Subtype.ext he
    exact (mem_filter.mp ht).2
  exact fun hs => mem_map.mpr ⟨s, mem_filter.mpr ⟨mem_attach _ _, hs⟩, rfl⟩

variable [DecidableEq C]

/-- Canonical recording of one block in a coloring. -/
def encode (Z : ∀ i, X → U i) (label : S → X → C) (P : Finset C) (y : X) (b : B) :
    G.Atom U P :=
  ⟨b, (fun i => Z i y), fun s => if h : label s y ∈ P then some ⟨label s y, h⟩ else none⟩

variable {Z : ∀ i, X → U i} {label : S → X → C}

@[simp] theorem encode_fst (y : X) (b : B) : (G.encode Z label P y b).1 = b := rfl

theorem encode_injective (y : X) : Function.Injective (G.encode Z label P y) :=
  fun _ _ h => congrArg Sigma.fst h

theorem id_injOn (y : X) :
    Set.InjOn Sigma.fst {a : G.Atom U P | G.encode Z label P y a.1 = a} := by
  intro a ha b hb e
  exact Eq.trans (Eq.symm ha) ((congrArg (G.encode Z label P y) e).trans hb)

@[simp] theorem marked_encode (y : X) (b : B) :
    G.marked (G.encode Z label P y b) = (G.sites b).filter fun s => label s y ∈ P := by
  ext s
  by_cases hs : s ∈ G.sites b
  · rw [G.mem_marked (G.encode Z label P y b) ⟨s, hs⟩]
    simp [encode, hs]
  exact iff_of_false (fun h => hs (G.marked_subset _ h)) (fun h => hs (mem_filter.mp h).1)

theorem users_encode (rows : ∀ i, U i → Finset V) (y : X) (b : B) :
    G.users rows (G.encode Z label P y b) =
      (∑ i ∈ G.islands b, (rows i (Z i y)).card) +
        ((G.sites b).filter fun s => label s y ∈ P).card := by
  rw [users, marked_encode, ← sum_attach (G.islands b), attach_eq_univ]
  rfl

variable [DecidableEq I] [DecidableEq S] [∀ i, Nonempty (U i)] [Nonempty C]

/-- The canonical family of labeled discovery blocks for the given layout.
Default values at unprescribed coordinates are never charged. -/
def family (Ω : Finset X) (Z : ∀ i, X → U i) (label : S → X → C) (P : Finset C) :
    AtomFamily Ω Z label (G.Atom U P) where
  active a y := G.encode Z label P y a.1 = a
  islands a := G.islands a.1
  sites := G.marked
  islandTag a i := if h : i ∈ G.islands a.1 then a.2.1 ⟨i, h⟩ else Classical.arbitrary _
  siteTag a s := if h : s ∈ G.sites a.1 then
      ((a.2.2 ⟨s, h⟩).map Subtype.val).getD (Classical.arbitrary _)
    else Classical.arbitrary _
  hit_island := by
    rintro y _ ⟨b, z⟩ he i hi
    change G.encode Z label P y b = ⟨b, z⟩ at he
    obtain rfl := sigma_mk_injective (i := b) he
    rw [dif_pos hi]
  hit_site := by
    rintro y _ ⟨b, z⟩ he s hs
    change G.encode Z label P y b = ⟨b, z⟩ at he
    obtain rfl := sigma_mk_injective (i := b) he
    change s ∈ G.marked (G.encode Z label P y b) at hs
    rw [G.marked_encode] at hs
    obtain ⟨hs, hm⟩ := mem_filter.mp hs
    simp [hs, hm]
  disj_islands := by
    intro y _ a ha b hb hab
    exact G.disj_islands (Set.mem_univ _) (Set.mem_univ _)
      (fun e => hab (G.id_injOn y ha hb e))
  disj_sites := by
    intro y _ a ha b hb hab
    exact Disjoint.mono (G.marked_subset _) (G.marked_subset _)
      (G.disj_sites (Set.mem_univ _) (Set.mem_univ _) (fun e => hab (G.id_injOn y ha hb e)))

variable {Ω : Finset X} {μ : X → ℝ} {w : ∀ i, U i → ℝ} {p : S → ℝ}

@[simp] theorem family_cost (a : G.Atom U P) :
    (G.family Ω Z label P).cost w p a = G.weight w p a := by
  unfold AtomFamily.cost weight
  congr 1
  · change (∏ i ∈ G.islands a.1, w i (if h : i ∈ G.islands a.1 then
        a.2.1 ⟨i, h⟩ else Classical.arbitrary _)) = _
    rw [← prod_attach, attach_eq_univ]
    exact prod_congr rfl fun i _ => by rw [dif_pos i.property]
  · change (∏ s ∈ G.marked a, p s) = _
    rw [marked, prod_map, attach_eq_univ, prod_filter]
    rfl

variable [∀ i, DecidableEq (U i)]

/-- The full specified-support weight applies to any collection of
simultaneously observed records. -/
theorem mass_le (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hj : SupportBound Ω μ Z label w p) (D : Finset (G.Atom U P)) :
    (∑ y ∈ Ω with ∀ a ∈ D, G.encode Z label P y a.1 = a, μ y) ≤ ∏ a ∈ D, G.weight w p a := by
  have h := (G.family Ω Z label P).mass_le hμ hw hp hj D
  simp only [family_cost] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr _ fun _ _ => rfl
  ext y
  rw [mem_filter, mem_filter]
  rfl

/-- Exterior support bound for any fixed record, allowing additional
requirements on the encountered blocks and unsuccessful tests. -/
theorem exterior (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hj : SupportBound Ω μ Z label w p) (D : Finset (G.Atom U P))
    (E : Finset X) (hE : E ⊆ Ω) (ha : ∀ y ∈ E, ∀ a ∈ D, G.encode Z label P y a.1 = a)
    (J : Finset I) (F : Finset S) (hJ : Disjoint (D.biUnion fun a => G.islands a.1) J)
    (hF : Disjoint (D.biUnion G.marked) F) :
    Exterior E μ Z label J F (∏ a ∈ D, G.weight w p a) w p := by
  simpa only [family_cost] using
    (G.family Ω Z label P).exterior hμ hw hp hj D E hE ha J F hJ hF

end BlockLayout

end

end Endpoint.Explore
