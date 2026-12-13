import Potts.Forest.Defs

/-! # Active trees before and after inserting one hard edge

`OneEdge G G' u v` says that `G'` is `G` with the edge `uv` added. For a
state `x` and a label pair `(a,b)` this file compares the active trees
(`Endpoint.Pinning.Cube.Active` with live set `univ`) of the two graphs:

* a set containing neither `u` nor `v` (or not both, with the other endpoint
  outside the `{a,b}`-support) is active in `G'` iff it is active in `G`;
* an active tree of `G'` containing `u` contains an active tree of `G`
  through `u` (`exists_active_sub`);
* if `u, v` lie in one active tree of `G`, no active tree of `G'` contains `u`
  (the new edge closes a cycle);
* two active trees through `u` and `v` merge into one active tree of `G'`.

From these, `trees G'` is computed at a state with `x u ≠ x v`, both in
`{a,b}`, in each of the four cases of FLAGS.md §2.
-/

open Finset Endpoint.Pinning

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Reachability inside closed pieces -/

theorem sym2_subtype_eq {S : Set V} {k j p q : S} :
    s(k, j) = s(p, q) ↔ s(k.1, j.1) = s(p.1, q.1) := by
  simp only [Sym2.eq_iff, Subtype.ext_iff]

/-- Inside `B`, everything reachable from a vertex of a closed piece `A` stays
in `A` and is reachable inside `A`. -/
theorem reach_closed {K : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B)
    (hcl : ∀ k ∈ A, ∀ j ∈ B, K.Adj k j → j ∈ A) {i : V} (hi : i ∈ A) {k : B}
    (h : (K.induce B).Reachable ⟨i, hAB hi⟩ k) :
    ∃ hk : k.1 ∈ A, (K.induce A).Reachable ⟨i, hi⟩ ⟨k.1, hk⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨hi, SimpleGraph.Reachable.refl _⟩
  | @tail p q _ hadj ih =>
    obtain ⟨hp, hr⟩ := ih
    have hq : q.1 ∈ A := hcl p.1 hp q.1 q.2 hadj
    exact ⟨hq, hr.trans (SimpleGraph.Adj.reachable
      (show (K.induce A).Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩ from hadj))⟩

/-- A graph induced on `B` is acyclic if every vertex lies in an acyclic piece
`A ⊆ B` that no edge of `B` leaves. -/
theorem isAcyclic_induce_of_pieces {K : SimpleGraph V} {B : Set V}
    (hp : ∀ i ∈ B, ∃ A ⊆ B, i ∈ A ∧ (∀ k ∈ A, ∀ j ∈ B, K.Adj k j → j ∈ A) ∧
      (K.induce A).IsAcyclic) :
    (K.induce B).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro p q hpq
  rw [SimpleGraph.isBridge_iff]
  intro hr
  obtain ⟨A, hAB, hpA, hcl, hacyc⟩ := hp p.1 p.2
  have hqA : q.1 ∈ A := hcl p.1 hpA q.1 q.2 hpq
  set K' := K.deleteEdges {s(p.1, q.1)}
  have h1 : (K.induce B).deleteEdges {s(p, q)} ≤ K'.induce B := by
    intro k j hkj
    rw [SimpleGraph.deleteEdges_adj] at hkj
    refine (SimpleGraph.deleteEdges_adj ..).mpr ⟨hkj.1, fun hs => hkj.2 ?_⟩
    rw [Set.mem_singleton_iff] at hs ⊢
    exact sym2_subtype_eq.mpr hs
  have hr' : (K'.induce B).Reachable ⟨p.1, hAB hpA⟩ q := hr.mono h1
  have hcl' : ∀ k ∈ A, ∀ j ∈ B, K'.Adj k j → j ∈ A := fun k hk j hj hkj =>
    hcl k hk j hj (SimpleGraph.deleteEdges_le _ hkj)
  obtain ⟨_, hrA⟩ := reach_closed hAB hcl' hpA hr'
  have h2 : K'.induce A ≤ (K.induce A).deleteEdges {s(⟨p.1, hpA⟩, ⟨q.1, hqA⟩)} := by
    intro k j hkj
    have hkj' := (SimpleGraph.deleteEdges_adj ..).mp hkj
    refine (SimpleGraph.deleteEdges_adj ..).mpr ⟨hkj'.1, fun hs => hkj'.2 ?_⟩
    rw [Set.mem_singleton_iff] at hs ⊢
    exact sym2_subtype_eq.mp hs
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc)
    (show (K.induce A).Adj ⟨p.1, hpA⟩ ⟨q.1, hqA⟩ from hpq)
  exact (SimpleGraph.isBridge_iff.mp hbr) (hrA.mono h2)

/-! ### One added edge -/

/-- `G'` is `G` with the edge `uv` added. -/
def OneEdge (G G' : SimpleGraph V) (u v : V) : Prop :=
  ∀ i j, G'.Adj i j ↔ G.Adj i j ∨ s(i, j) = s(u, v)

variable {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u v : V}
  {L : V → Finset ℕ} {x : V → ℕ} {a b : ℕ}

theorem OneEdge.le (h : OneEdge G G' u v) : G ≤ G' := fun i j hij => (h i j).mpr (Or.inl hij)

theorem OneEdge.adj (h : OneEdge G G' u v) : G'.Adj u v := (h u v).mpr (Or.inr rfl)

theorem OneEdge.symm (h : OneEdge G G' u v) : OneEdge G G' v u := fun i j => by
  rw [h i j, Sym2.eq_swap (a := v)]

theorem OneEdge.ne (h : OneEdge G G' u v) : u ≠ v := h.adj.ne

/-- Two active trees sharing a vertex coincide. -/
theorem active_eq {H : SimpleGraph V} [DecidableRel H.Adj] {D E : Finset V} (hD : Cube.Active H L univ x a b D)
    (hE : Cube.Active H L univ x a b E) {i : V} (hiD : i ∈ D) (hiE : i ∈ E) : D = E :=
  Subset.antisymm (hD.sub hE hiD hiE) (hE.sub hD hiE hiD)

/-- Activity does not see the new edge unless both endpoints are in the set,
or one is in it and the other carries a label of the pair. -/
theorem active_iff_of_not_both (h : OneEdge G G' u v) {D : Finset V}
    (hD : ¬ (u ∈ D ∧ v ∈ D)) (hu : u ∈ D → ¬ (x v = a ∨ x v = b))
    (hv : v ∈ D → ¬ (x u = a ∨ x u = b)) :
    Cube.Active G' L univ x a b D ↔ Cube.Active G L univ x a b D := by
  have e : G'.induce (↑D : Set V) = G.induce (↑D : Set V) := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [SimpleGraph.induce_adj]
    rw [h i j, or_iff_left]
    intro hs
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hD ⟨hi, hj⟩
    · exact hD ⟨hj, hi⟩
  have hcl : ∀ i ∈ D, (∀ j, G'.Adj i j → (x j = a ∨ x j = b) → j ∈ D) ↔
      (∀ j, G.Adj i j → (x j = a ∨ x j = b) → j ∈ D) := by
    intro i hi
    refine ⟨fun H j hij hj => H j (h.le hij) hj, fun H j hij hj => ?_⟩
    rcases (h i j).mp hij with hij | hs
    · exact H j hij hj
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hj (hu hi)
      · exact absurd hj (hv hi)
  unfold Cube.Active
  rw [e]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun i hi => (hcl i hi).mp (h4 i hi)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun i hi => (hcl i hi).mpr (h4 i hi)⟩

/-- Activity is unchanged when the two endpoints are not both in the support. -/
theorem active_iff_of_not_support (h : OneEdge G G' u v)
    (hs : ¬ ((x u = a ∨ x u = b) ∧ (x v = a ∨ x v = b))) (D : Finset V) :
    Cube.Active G' L univ x a b D ↔ Cube.Active G L univ x a b D := by
  have aux : (∀ i ∈ D, (x i = a ∨ x i = b) ∧ a ∈ L i ∧ b ∈ L i) →
      (Cube.Active G' L univ x a b D ↔ Cube.Active G L univ x a b D) := fun hl =>
    active_iff_of_not_both h (fun huv => hs ⟨(hl u huv.1).1, (hl v huv.2).1⟩)
      (fun hu hv => hs ⟨(hl u hu).1, hv⟩) (fun hv hu => hs ⟨hu, (hl v hv).1⟩)
  exact ⟨fun hD => (aux hD.2.2.1).mp hD, fun hD => (aux hD.2.2.1).mpr hD⟩

/-- An active tree of the larger graph contains an active tree of the smaller
graph through any of its vertices. -/
theorem exists_active_sub (hle : G ≤ G') {D : Finset V} (hD : Cube.Active G' L univ x a b D)
    {i : V} (hi : i ∈ D) : ∃ P, Cube.Active G L univ x a b P ∧ i ∈ P ∧ P ⊆ D := by
  classical
  set P : Finset V := D.filter fun j =>
    ∃ hj : j ∈ D, (G.induce (↑D : Set V)).Reachable ⟨i, hi⟩ ⟨j, hj⟩ with hPdef
  have hPD : P ⊆ D := filter_subset _ _
  have hiP : i ∈ P := mem_filter.mpr ⟨hi, hi, SimpleGraph.Reachable.refl _⟩
  have hcl : ∀ k ∈ (↑P : Set V), ∀ j ∈ (↑D : Set V), G.Adj k j → j ∈ (↑P : Set V) := by
    intro k hk j hj hkj
    obtain ⟨hkD, hkr⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨hj, hj, hkr.trans (SimpleGraph.Adj.reachable
      (show (G.induce (↑D : Set V)).Adj ⟨k, hkD⟩ ⟨j, hj⟩ from hkj))⟩
  have hPD' : (↑P : Set V) ⊆ ↑D := coe_subset.mpr hPD
  have hreach : ∀ k : (↑P : Set V), (G.induce (↑P : Set V)).Reachable ⟨i, hiP⟩ k := by
    rintro ⟨k, hk⟩
    obtain ⟨hkD, hkr⟩ := (mem_filter.mp hk).2
    obtain ⟨_, hr⟩ := reach_closed (k := ⟨k, hkD⟩) hPD' hcl hiP hkr
    exact hr
  have hconn : (G.induce (↑P : Set V)).Connected := by
    have : Nonempty (↑P : Set V) := ⟨⟨i, hiP⟩⟩
    exact ⟨fun p q => (hreach p).symm.trans (hreach q)⟩
  let f : G.induce (↑P : Set V) →g G'.induce (↑D : Set V) :=
    { toFun := fun k => ⟨k.1, hPD k.2⟩, map_rel' := fun hkj => hle hkj }
  have hinj : Function.Injective f := fun p q hpq => by
    have := congrArg Subtype.val hpq
    exact Subtype.ext this
  have hacyc : (G.induce (↑P : Set V)).IsAcyclic := hD.2.1.isAcyclic.comap f hinj
  refine ⟨P, ⟨subset_univ _, { connected := hconn, isAcyclic := hacyc },
    fun k hk => hD.2.2.1 k (hPD hk), fun k hk j hkj hj => ?_⟩, hiP, hPD⟩
  have hjD : j ∈ D := hD.2.2.2 k (hPD hk) j (hle hkj) hj
  exact hcl k hk j hjD hkj

/-- If `u` and `v` lie in one active tree of `G`, the new edge closes a cycle
and no active tree of `G'` contains `u`. -/
theorem not_mem_of_cycle (h : OneEdge G G' u v) (hnadj : ¬ G.Adj u v) {X : Finset V}
    (hX : Cube.Active G L univ x a b X) (huX : u ∈ X) (hvX : v ∈ X) {D : Finset V}
    (hD : Cube.Active G' L univ x a b D) : u ∉ D := by
  intro huD
  obtain ⟨P, hP, huP, hPD⟩ := exists_active_sub h.le hD huD
  have hPX : P = X := active_eq hP hX huP huX
  subst hPX
  have hvD : v ∈ D := hPD hvX
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hD.2.1.isAcyclic)
    (show (G'.induce (↑D : Set V)).Adj ⟨u, huD⟩ ⟨v, hvD⟩ from h.adj)
  apply SimpleGraph.isBridge_iff.mp hbr
  let φ : G.induce (↑P : Set V) →g
      (G'.induce (↑D : Set V)).deleteEdges {s(⟨u, huD⟩, ⟨v, hvD⟩)} :=
    { toFun := fun k => ⟨k.1, hPD k.2⟩
      map_rel' := fun {k j} hkj => by
        refine (SimpleGraph.deleteEdges_adj ..).mpr ⟨h.le hkj, fun hs => ?_⟩
        rw [Set.mem_singleton_iff, sym2_subtype_eq] at hs
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hnadj (by simp only at e1 e2; rw [← e1, ← e2]; exact hkj)
        · exact hnadj (by simp only at e1 e2; rw [← e1, ← e2]; exact hkj.symm) }
  exact (hP.2.1.connected.preconnected ⟨u, huP⟩ ⟨v, hvX⟩).map φ

/-- Two active trees through `u` and `v` merge into one active tree of `G'`. -/
theorem active_union (h : OneEdge G G' u v) {X Y : Finset V}
    (hX : Cube.Active G L univ x a b X) (hY : Cube.Active G L univ x a b Y)
    (huX : u ∈ X) (hvY : v ∈ Y) (hXY : X ≠ Y) :
    Cube.Active G' L univ x a b (X ∪ Y) := by
  have hvX : v ∉ X := fun hvX => hXY (active_eq hX hY hvX hvY)
  have hlab : ∀ i ∈ X ∪ Y, (x i = a ∨ x i = b) ∧ a ∈ L i ∧ b ∈ L i := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact hX.2.2.1 i hi
    · exact hY.2.2.1 i hi
  set B : Set V := ↑(X ∪ Y) with hB
  have hXB : (↑X : Set V) ⊆ B := by rw [hB, coe_union]; exact Set.subset_union_left
  have hYB : (↑Y : Set V) ⊆ B := by rw [hB, coe_union]; exact Set.subset_union_right
  have hclX : ∀ k ∈ (↑X : Set V), ∀ j ∈ B, G.Adj k j → j ∈ (↑X : Set V) :=
    fun k hk j hj hkj => hX.2.2.2 k hk j hkj (hlab j hj).1
  have hclY : ∀ k ∈ (↑Y : Set V), ∀ j ∈ B, G.Adj k j → j ∈ (↑Y : Set V) :=
    fun k hk j hj hkj => hY.2.2.2 k hk j hkj (hlab j hj).1
  have hacyc0 : (G.induce B).IsAcyclic := by
    refine isAcyclic_induce_of_pieces fun i hi => ?_
    rcases mem_union.mp (show i ∈ X ∪ Y from hi) with hi | hi
    · exact ⟨↑X, hXB, hi, hclX, hX.2.1.isAcyclic⟩
    · exact ⟨↑Y, hYB, hi, hclY, hY.2.1.isAcyclic⟩
  have huB : u ∈ B := hXB huX
  have hvB : v ∈ B := hYB hvY
  have hnr : ¬ (G.induce B).Reachable ⟨u, huB⟩ ⟨v, hvB⟩ := by
    intro hr
    obtain ⟨hv', _⟩ := reach_closed (k := ⟨v, hvB⟩) hXB hclX huX hr
    exact hvX hv'
  have hle : G'.induce B ≤ G.induce B ⊔ SimpleGraph.edge ⟨u, huB⟩ ⟨v, hvB⟩ := by
    intro p q hpq
    rw [SimpleGraph.sup_adj]
    rcases (h p.1 q.1).mp hpq with hpq' | hs
    · exact Or.inl hpq'
    · right
      rw [SimpleGraph.edge_adj]
      refine ⟨?_, hpq.ne⟩
      rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨Subtype.ext e1, Subtype.ext e2⟩
      · exact Or.inr ⟨Subtype.ext e1, Subtype.ext e2⟩
  have hacyc : (G'.induce B).IsAcyclic :=
    (hacyc0.sup_edge_of_not_reachable hnr).anti hle
  have hconn : (G'.induce B).Connected := by
    rw [hB, coe_union]
    refine SimpleGraph.connected_induce_union ?_ ?_ huX hvY h.adj
    · exact hX.2.1.connected.preconnected.mono fun p q hpq => h.le hpq
    · exact hY.2.1.connected.preconnected.mono fun p q hpq => h.le hpq
  refine ⟨subset_univ _, { connected := hconn, isAcyclic := hacyc }, hlab, ?_⟩
  intro k hk j hkj hj
  rcases (h k j).mp hkj with hkj | hs
  · rcases mem_union.mp hk with hk | hk
    · exact mem_union_left _ (hX.2.2.2 k hk j hkj hj)
    · exact mem_union_right _ (hY.2.2.2 k hk j hkj hj)
  · rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mem_union_right _ hvY
    · exact mem_union_left _ huX

end

end Potts.Toggle
