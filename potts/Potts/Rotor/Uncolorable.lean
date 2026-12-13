import Potts.Rotor.Count
import Potts.Rotor.Greedy
import Mathlib.Data.Fintype.BigOperators

/-! # Hard-uncolorable components (COUNT.md §2, note 03 §3 (5), (7))

Let `G` be connected with degree lists and hard-uncolorable.

* Every nonempty edge deletion is hard colorable: each component of
  `G - S` contains an endpoint of a deleted edge, a vertex with a spare
  color (`colorable_deleteEdges`).
* For an edge `ij`, every coloring of `G - i` saturates `i`, so copying
  the color of `j` into `i` is a bijection onto the colorings of `G - e`
  (all of which are monochromatic on `e`): `Z₀(G - e) = Z₀(G - i)`. By
  connectedness `Z_* = Z₀(G - v)` does not depend on `v`, and `Z_* > 0`.
* For a set `S` of edges containing `e`, blank a fixed endpoint of every
  other edge of `S`: `Z₀(G - S) ≤ A^{|S|-1} Z_*` with `A = max(1,q) K`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

/-- The number `q` of colors in the union of the lists. -/
def numColors (L : V → Finset C) : ℕ := (univ.biUnion L).card

/-! ### Helpers -/

/-- A hard partial coloring without blanks is a proper coloring. -/
theorem colorable_of_total {H : SimpleGraph V} [DecidableRel H.Adj] {x : V → Option C}
    (hx : HardP H L x) (hb : ∀ v, x v ≠ none) : Colorable H univ L := by
  refine ⟨fun v => (x v).get (Option.isSome_iff_ne_none.mpr (hb v)), fun v _ => ?_,
    fun u _ v _ huv h => ?_⟩
  · exact hx.1 v _ (Option.some_get _).symm
  · have h' : (x u).get (Option.isSome_iff_ne_none.mpr (hb u)) =
        (x v).get (Option.isSome_iff_ne_none.mpr (hb v)) := h
    exact hx.2 u v huv _ (Option.some_get _).symm (by rw [h', Option.some_get])

theorem hardP_mono {H H' : SimpleGraph V} (hle : H ≤ H') {x : V → Option C}
    (hx : HardP H' L x) : HardP H L x :=
  ⟨hx.1, fun u v huv => hx.2 u v (hle huv)⟩

/-- Filling a blank with a color free in its neighbourhood keeps the state hard. -/
theorem hardP_update {H : SimpleGraph V} [DecidableRel H.Adj] {x : V → Option C} {h : V} {c : C}
    (hx : HardP H L x) (hc : c ∈ L h) (hfree : ∀ u ∈ nbr H univ h, x u ≠ some c) :
    HardP H L (Function.update x h (some c)) := by
  refine ⟨fun v k hk => ?_, fun u v huv k hu hv => ?_⟩
  · by_cases hvh : v = h
    · subst hvh
      rw [Function.update_self] at hk
      exact (Option.some.inj hk) ▸ hc
    · rw [Function.update_of_ne hvh] at hk
      exact hx.1 v k hk
  · by_cases hu' : u = h
    · subst hu'
      have hvu : v ≠ u := fun e => huv.ne e.symm
      rw [Function.update_self] at hu
      rw [Function.update_of_ne hvu] at hv
      exact hfree v (mem_nbr.mpr ⟨mem_univ _, huv⟩) (hv.trans hu.symm)
    · rw [Function.update_of_ne hu'] at hu
      by_cases hv' : v = h
      · subst hv'
        rw [Function.update_self] at hv
        exact hfree u (mem_nbr.mpr ⟨mem_univ _, huv.symm⟩) (hu.trans hv.symm)
      · rw [Function.update_of_ne hv'] at hv
        exact hx.2 u v huv k hu hv

theorem zpart_congr_graph {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (h : H = H') (J : Finset V) : Zpart H L J = Zpart H' L J := by
  subst h
  rfl

theorem colorable_congr_graph {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (h : H = H') {U : Finset V} (hc : Colorable H U L) : Colorable H' U L := by
  subst h
  exact hc

theorem degree_deleteEdges_le (hd : ∀ v, G.degree v ≤ (L v).card) (s : Set (Sym2 V))
    [DecidableRel (G.deleteEdges s).Adj] (v : V) : (G.deleteEdges s).degree v ≤ (L v).card :=
  (SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le s)).trans (hd v)

theorem adj_of_mem_edgeFinset {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) {a b : V}
    (h : s(a, b) ∈ S) : G.Adj a b := by
  have := hS h
  rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this

/-- An endpoint of a deleted edge has a spare color in `G - S`. -/
theorem strict_of_deleted (hd : ∀ v, G.degree v ≤ (L v).card) {S : Finset (Sym2 V)}
    {a b : V} (hab : G.Adj a b) (he : s(a, b) ∈ S) :
    (nbr (G.deleteEdges (S : Set (Sym2 V))) univ a).card < (L a).card := by
  have hsub : nbr (G.deleteEdges (S : Set (Sym2 V))) univ a ⊆ (nbr G univ a).erase b := by
    intro u hu
    rw [mem_nbr, SimpleGraph.deleteEdges_adj] at hu
    refine mem_erase.mpr ⟨?_, mem_nbr.mpr ⟨mem_univ _, hu.2.1⟩⟩
    rintro rfl
    exact hu.2.2 (mem_coe.mpr he)
  have hb : b ∈ nbr G univ a := mem_nbr.mpr ⟨mem_univ _, hab⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hb] at h1
  have h2 := degList_univ hd a (mem_univ a)
  have h3 : 0 < (nbr G univ a).card := card_pos.mpr ⟨b, hb⟩
  omega

/-- **Nonempty edge deletions are colorable.** -/
theorem colorable_deleteEdges (hconn : G.Connected) (hd : ∀ v, G.degree v ≤ (L v).card)
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (hne : S.Nonempty) :
    Colorable (G.deleteEdges (S : Set (Sym2 V))) univ L := by
  set H := G.deleteEdges (S : Set (Sym2 V)) with hH
  have hdH : DegList H univ L := degList_univ (degree_deleteEdges_le hd _)
  apply colorable_of_comps
  intro r
  obtain ⟨e0, he0⟩ := hne
  have key : ∃ a b, a ∈ comp H r ∧ G.Adj a b ∧ s(a, b) ∈ S := by
    revert he0
    refine Sym2.ind (fun a0 b0 he0 => ?_) e0
    have hab0 := adj_of_mem_edgeFinset hS he0
    by_cases ha0 : a0 ∈ comp H r
    · exact ⟨a0, b0, ha0, hab0, he0⟩
    · obtain ⟨p, hp⟩ := walk_of_reachable (hconn.preconnected r a0)
      obtain ⟨u, w, hu, hw, huw, -, -⟩ := hp.first_exit (self_mem_comp r) ha0
      refine ⟨u, w, hu, huw, ?_⟩
      by_contra hn
      exact hw (comp_closed hu ((SimpleGraph.deleteEdges_adj).mpr ⟨huw, fun h => hn (mem_coe.mp h)⟩))
  obtain ⟨a, b, ha, hab, he⟩ := key
  refine colorable_of_strict (connIn_comp r) (degList_comp hdH r) ha ?_
  rw [nbr_comp ha]
  exact strict_of_deleted hd hab he

/-- **(5)** `Z₀(G - i) = Z₀(G - e)` for an edge `e = ij`. -/
theorem zpart_vertex_eq_edge (hd : ∀ v, G.degree v ≤ (L v).card)
    (hunc : ¬ Colorable G univ L) {i j : V} (hij : G.Adj i j) :
    Zpart G L {i} = Zpart (G.deleteEdges {s(i, j)}) L ∅ := by
  set H := G.deleteEdges {s(i, j)} with hH
  have hGd := degList_univ hd
  have hHadj : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(i, j) := by
    intro u v
    rw [hH, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  have hji : j ≠ i := hij.ne.symm
  have hjn : j ∈ nbr G univ i := mem_nbr.mpr ⟨mem_univ _, hij⟩
  unfold Zpart
  refine card_bij' (fun x _ => Function.update x i (x j)) (fun σ _ => Function.update σ i none)
    ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxh, hxb⟩ := mem_zset.mp hx
    have hxi : x i = none := mem_blanksOf.mp (hxb ▸ mem_singleton_self i)
    have hxv : ∀ v, v ≠ i → x v ≠ none := fun v hv h =>
      hv (mem_singleton.mp (hxb ▸ mem_blanksOf.mpr h))
    have hnf : ¬ Fill G univ L x i := by
      rintro ⟨c, hc, hfree⟩
      apply hunc
      refine colorable_of_total (hardP_update hxh hc hfree) (fun v => ?_)
      by_cases hvi : v = i
      · subst hvi; simp
      · rw [Function.update_of_ne hvi]; exact hxv v hvi
    obtain ⟨-, hinj⟩ := sat (hGd i (mem_univ i)) hnf
    obtain ⟨k, hk, hxj⟩ := sat_mem (hGd i (mem_univ i)) hnf hjn
    rw [mem_zset, hxj]
    refine ⟨hardP_update (hardP_mono (SimpleGraph.deleteEdges_le _) hxh) hk ?_, ?_⟩
    · intro u hu hxu
      rw [mem_nbr, hHadj] at hu
      have hun : u ∈ nbr G univ i := mem_nbr.mpr ⟨mem_univ _, hu.2.1⟩
      have : u = j := hinj hun hjn (hxu.trans hxj.symm)
      exact hu.2.2 (by rw [this])
    · ext v
      simp only [mem_blanksOf, Finset.notMem_empty, iff_false]
      by_cases hvi : v = i
      · subst hvi; simp
      · rw [Function.update_of_ne hvi]; exact hxv v hvi
  · intro σ hσ
    obtain ⟨hσh, hσb⟩ := mem_zset.mp hσ
    have hσv : ∀ v, σ v ≠ none := fun v h => by
      have := mem_blanksOf.mpr h
      rw [hσb] at this
      simp at this
    have hij' : σ i = σ j := by
      by_contra hne
      apply hunc
      refine colorable_of_total ⟨hσh.1, fun u v huv k hu hv => ?_⟩ hσv
      by_cases he : s(u, v) = s(i, j)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (hu.trans hv.symm)
        · exact hne (hv.trans hu.symm)
      · exact hσh.2 u v ((hHadj u v).mpr ⟨huv, he⟩) k hu hv
    rw [mem_zset]
    refine ⟨⟨fun v k hk => ?_, fun u v huv k hu hv => ?_⟩, ?_⟩
    · by_cases hvi : v = i
      · subst hvi; simp at hk
      · rw [Function.update_of_ne hvi] at hk; exact hσh.1 v k hk
    · have hui : u ≠ i := fun h => by subst h; simp at hu
      have hvi : v ≠ i := fun h => by subst h; simp at hv
      rw [Function.update_of_ne hui] at hu
      rw [Function.update_of_ne hvi] at hv
      refine hσh.2 u v ((hHadj u v).mpr ⟨huv, fun he => ?_⟩) k hu hv
      rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hui h1
      · exact hvi h2
    · ext v
      simp only [mem_blanksOf, mem_singleton]
      by_cases hvi : v = i
      · subst hvi; simp
      · rw [Function.update_of_ne hvi]; exact iff_of_false (hσv v) hvi
  · intro x hx
    obtain ⟨-, hxb⟩ := mem_zset.mp hx
    have hxi : x i = none := mem_blanksOf.mp (hxb ▸ mem_singleton_self i)
    rw [Function.update_idem, ← hxi, Function.update_eq_self]
  · intro σ hσ
    have hσb := (mem_zset.mp hσ).2
    have hσh := (mem_zset.mp hσ).1
    have hσv : ∀ v, σ v ≠ none := fun v h => by
      have := mem_blanksOf.mpr h
      rw [hσb] at this
      simp at this
    have hij' : σ i = σ j := by
      by_contra hne
      apply hunc
      refine colorable_of_total ⟨hσh.1, fun u v huv k hu hv => ?_⟩ hσv
      by_cases he : s(u, v) = s(i, j)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (hu.trans hv.symm)
        · exact hne (hv.trans hu.symm)
      · exact hσh.2 u v ((hHadj u v).mpr ⟨huv, he⟩) k hu hv
    rw [Function.update_of_ne hji, Function.update_idem, ← hij', Function.update_eq_self]

/-- `Z_* = Z₀(G - v)` does not depend on `v`. -/
theorem zpart_vertex_const (hconn : G.Connected) (hd : ∀ v, G.degree v ≤ (L v).card)
    (hunc : ¬ Colorable G univ L) (u v : V) : Zpart G L {u} = Zpart G L {v} := by
  have hstep : ∀ a b, G.Adj a b → Zpart G L {a} = Zpart G L {b} := by
    intro a b hab
    rw [zpart_vertex_eq_edge hd hunc hab, zpart_vertex_eq_edge hd hunc hab.symm]
    apply zpart_congr_graph
    rw [Sym2.eq_swap]
  obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hstep _ _ h).trans ih

/-- `Z_* > 0` when `G` has an edge. -/
theorem zstar_pos (hconn : G.Connected) (hd : ∀ v, G.degree v ≤ (L v).card)
    (hunc : ¬ Colorable G univ L) {a b : V} (hab : G.Adj a b) (v : V) :
    0 < Zpart G L {v} := by
  rw [zpart_vertex_const hconn hd hunc v a, zpart_vertex_eq_edge hd hunc hab]
  have hmem : s(a, b) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hab
  have hcol := colorable_deleteEdges (L := L) hconn hd (singleton_subset_iff.mpr hmem)
    (singleton_nonempty _)
  have hcol' : Colorable (G.deleteEdges {s(a, b)}) univ L :=
    colorable_congr_graph (by rw [coe_singleton]) hcol
  obtain ⟨σ, hσL, hσp⟩ := hcol'
  apply card_pos.mpr
  refine ⟨fun v => some (σ v), mem_zset.mpr ⟨⟨fun v k hk => ?_, fun u v huv k hu hv => ?_⟩, ?_⟩⟩
  · rw [← Option.some.inj hk]; exact hσL v (mem_univ v)
  · exact hσp u (mem_univ u) v (mem_univ v) huv
      ((Option.some.inj hu).trans (Option.some.inj hv).symm)
  · ext v; simp [mem_blanksOf]

/-- **(7)** `Z₀(G - S) ≤ A^{|S|-1} Z_*` with `A = max(1, q) K`. -/
theorem zpart_deleteEdges_le (hconn : G.Connected) (hd : ∀ v, G.degree v ≤ (L v).card)
    (hunc : ¬ Colorable G univ L) {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (hne : S.Nonempty) (v : V) :
    Zpart (G.deleteEdges (S : Set (Sym2 V))) L ∅ ≤
      (max 1 (numColors L) * rotorK (Fintype.card V)) ^ (S.card - 1) * Zpart G L {v} := by
  obtain ⟨e, he⟩ := hne
  revert he
  refine Sym2.ind (fun i j he => ?_) e
  have hij : G.Adj i j := adj_of_mem_edgeFinset hS he
  set H := G.deleteEdges {s(i, j)} with hH
  have hZ : Zpart G L {v} = Zpart H L ∅ :=
    (zpart_vertex_const hconn hd hunc v i).trans (zpart_vertex_eq_edge hd hunc hij)
  -- `H` is colorable with degree lists
  have hmem : s(i, j) ∈ G.edgeFinset := hS he
  have hcolH : Colorable H univ L := colorable_congr_graph (by rw [coe_singleton])
    (colorable_deleteEdges (L := L) hconn hd (singleton_subset_iff.mpr hmem) (singleton_nonempty _))
  have hdH := degree_deleteEdges_le (L := L) hd {s(i, j)}
  -- blank a fixed endpoint of every other deleted edge
  let ep : Sym2 V → V := fun f => (Quot.out f).1
  have hep : ∀ u w, ep s(u, w) = u ∨ ep s(u, w) = w := fun u w =>
    Sym2.mem_iff.mp (Sym2.out_fst_mem s(u, w))
  set J := (S.erase s(i, j)).image ep with hJ
  have hJcard : J.card ≤ S.card - 1 := card_image_le.trans (card_erase_of_mem he).le
  set q := numColors L with hq
  let Q : Finset (Option C) := (univ.biUnion L).image some
  have hQ : Q.card = q := card_image_of_injective _ (Option.some_injective _)
  let fiber : (V → Option C) → Finset (V → Option C) := fun y =>
    Fintype.piFinset (fun u => if u ∈ J then Q else {y u})
  have hfiber : ∀ y, (fiber y).card = q ^ J.card := by
    intro y
    simp only [fiber, Fintype.card_piFinset]
    rw [show (∏ u, (if u ∈ J then Q else ({y u} : Finset (Option C))).card) =
        ∏ u, (if u ∈ J then q else 1) from
      Finset.prod_congr rfl (fun u _ => by split_ifs <;> simp [hQ])]
    rw [prod_ite_mem univ J (fun _ => q), univ_inter, prod_const]
  -- step 1: the states of `G - S` embed into blanked states of `H` and fibers
  have hsub : zset (G.deleteEdges (S : Set (Sym2 V))) L ∅ ⊆ (zset H L J).biUnion fiber := by
    intro σ hσ
    obtain ⟨hσh, hσb⟩ := mem_zset.mp hσ
    have hσv : ∀ v, σ v ≠ none := fun v h => by
      have := mem_blanksOf.mpr h
      rw [hσb] at this
      simp at this
    let y : V → Option C := fun u => if u ∈ J then none else σ u
    refine mem_biUnion.mpr ⟨y, mem_zset.mpr ⟨⟨fun u k hk => ?_, fun u w huw k hu hw => ?_⟩, ?_⟩, ?_⟩
    · simp only [y] at hk
      split_ifs at hk
      exact hσh.1 u k hk
    · simp only [y] at hu hw
      split_ifs at hu hw with hu' hw'
      rw [hH, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huw
      by_cases hS' : s(u, w) ∈ S
      · have hm : ep s(u, w) ∈ J := mem_image_of_mem ep (mem_erase.mpr ⟨huw.2, hS'⟩)
        rcases hep u w with h | h
        · exact hu' (h ▸ hm)
        · exact hw' (h ▸ hm)
      · exact hσh.2 u w ((SimpleGraph.deleteEdges_adj).mpr ⟨huw.1, fun h => hS' (mem_coe.mp h)⟩)
          k hu hw
    · ext u
      simp only [mem_blanksOf, y]
      split_ifs with hu
      · simp [hu]
      · exact iff_of_false (hσv u) hu
    · rw [Fintype.mem_piFinset]
      intro u
      by_cases hu : u ∈ J
      · rw [if_pos hu]
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp (hσv u)
        rw [hk]
        exact mem_image_of_mem some (mem_biUnion.mpr ⟨u, mem_univ _, hσh.1 u k hk⟩)
      · rw [if_neg hu, mem_singleton]
        simp [y, hu]
  have h1 : Zpart (G.deleteEdges (S : Set (Sym2 V))) L ∅ ≤ Zpart H L J * q ^ J.card := by
    unfold Zpart
    calc (zset (G.deleteEdges (S : Set (Sym2 V))) L ∅).card
        ≤ ((zset H L J).biUnion fiber).card := card_le_card hsub
      _ ≤ ∑ y ∈ zset H L J, (fiber y).card := card_biUnion_le
      _ = (zset H L J).card * q ^ J.card := by
        rw [sum_congr rfl (fun y _ => hfiber y), sum_const, smul_eq_mul]
  -- step 2: the repair bound on `H`
  have h2 := zpart_le hdH hcolH J
  have hK : 0 < rotorK (Fintype.card V) := by
    unfold rotorK; exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  have hA : 0 < max 1 q * rotorK (Fintype.card V) :=
    Nat.mul_pos (lt_of_lt_of_le Nat.one_pos (le_max_left 1 q)) hK
  rw [hZ]
  calc Zpart (G.deleteEdges (S : Set (Sym2 V))) L ∅
      ≤ Zpart H L J * q ^ J.card := h1
    _ ≤ rotorK (Fintype.card V) ^ J.card * Zpart H L ∅ * q ^ J.card :=
        Nat.mul_le_mul_right _ h2
    _ = (q * rotorK (Fintype.card V)) ^ J.card * Zpart H L ∅ := by
        rw [mul_pow, Nat.mul_comm (rotorK (Fintype.card V) ^ J.card * Zpart H L ∅) (q ^ J.card),
          Nat.mul_assoc]
    _ ≤ (max 1 q * rotorK (Fintype.card V)) ^ J.card * Zpart H L ∅ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul_right _ (le_max_right 1 q)) _)
    _ ≤ (max 1 q * rotorK (Fintype.card V)) ^ (S.card - 1) * Zpart H L ∅ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA hJcard)

end Potts.Rotor
