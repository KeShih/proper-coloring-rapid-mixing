import Potts.Rotor.Uncolorable

/-! # Summary of (5) and the optional sharpening `A = 1 + K` (note 03, §3)

* `zstar_spec`: for every edge `ij` of a connected hard-uncolorable
  degree-list instance, `Z₀(G - ij) = Z₀(G - i) = Z₀(G - j) = Z₀(G - v) > 0`
  for every vertex `v`.
* `zpart_deleteEdge_le`: for a hard colorable `H` with degree lists and an
  edge `f = ab`, `Z₀(H - f) ≤ (1 + K) Z₀(H)`. A coloring of `H - f` that is
  not proper on `H` is monochromatic on `f`; blanking `a` encodes it
  injectively by a hard partial coloring of `H` with blank set `{a}`.
* `zpart_deleteEdges_le_sharp`: `Z₀(G - S) ≤ (1 + K)^{|S|-1} Z_*`, by adding
  the edges of `S - e` back to `G - S` one at a time (every intermediate
  graph is a nonempty edge deletion, hence colorable).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Rotor

variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*} [DecidableEq C]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

/-- **(5)** The common count `Z_*`. -/
theorem zstar_spec (hconn : G.Connected) (hd : ∀ v, G.degree v ≤ (L v).card)
    (hunc : ¬ Colorable G univ L) {i j : V} (hij : G.Adj i j) (v : V) :
    Zpart (G.deleteEdges {s(i, j)}) L ∅ = Zpart G L {i} ∧
      Zpart (G.deleteEdges {s(i, j)}) L ∅ = Zpart G L {j} ∧
      Zpart G L {i} = Zpart G L {v} ∧ 0 < Zpart G L {v} := by
  have h1 := (zpart_vertex_eq_edge hd hunc hij).symm
  exact ⟨h1, h1.trans (zpart_vertex_const hconn hd hunc i j),
    zpart_vertex_const hconn hd hunc i v, zstar_pos hconn hd hunc hij v⟩

/-- Adding back one edge: `Z₀(H - f) ≤ (1 + K) Z₀(H)` for a hard colorable `H`. -/
theorem zpart_deleteEdge_le {H : SimpleGraph V} [DecidableRel H.Adj]
    (hd : ∀ v, H.degree v ≤ (L v).card) (hcol : Colorable H univ L) {a b : V}
    (hab : H.Adj a b) :
    Zpart (H.deleteEdges {s(a, b)}) L ∅ ≤ (1 + rotorK (Fintype.card V)) * Zpart H L ∅ := by
  classical
  have hFadj : ∀ u v, (H.deleteEdges {s(a, b)}).Adj u v ↔ H.Adj u v ∧ s(u, v) ≠ s(a, b) := by
    intro u v
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  have hba : b ≠ a := hab.ne.symm
  unfold Zpart
  rw [← card_filter_add_card_filter_not (s := zset (H.deleteEdges {s(a, b)}) L ∅)
    (fun σ => σ a = σ b)]
  have h1 : ((zset (H.deleteEdges {s(a, b)}) L ∅).filter (fun σ => σ a = σ b)).card ≤
      (zset H L {a}).card := by
    refine card_le_card_of_injOn (fun σ => Function.update σ a none) ?_ ?_
    · intro σ hσ
      show Function.update σ a none ∈ zset H L {a}
      obtain ⟨hσF, hσab⟩ := mem_filter.mp (mem_coe.mp hσ)
      obtain ⟨hσh, hσb⟩ := mem_zset.mp hσF
      refine mem_zset.mpr ⟨⟨fun v k hk => ?_, fun u v huv k hu hv => ?_⟩, ?_⟩
      · by_cases hva : v = a
        · rw [hva, Function.update_self] at hk; cases hk
        · rw [Function.update_of_ne hva] at hk; exact hσh.1 v k hk
      · by_cases hua : u = a
        · rw [hua, Function.update_self] at hu; cases hu
        by_cases hva : v = a
        · rw [hva, Function.update_self] at hv; cases hv
        rw [Function.update_of_ne hua] at hu
        rw [Function.update_of_ne hva] at hv
        refine hσh.2 u v ((hFadj u v).mpr ⟨huv, fun he => ?_⟩) k hu hv
        rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨-, h⟩
        · exact hua h
        · exact hva h
      · ext v
        simp only [mem_blanksOf, mem_singleton]
        by_cases hva : v = a
        · simp [hva]
        · rw [Function.update_of_ne hva]
          have : v ∉ blanksOf σ := by rw [hσb]; simp
          simp only [mem_blanksOf] at this
          simp [this, hva]
    · intro σ hσ τ hτ he
      simp only at he
      have hσab := (mem_filter.mp (mem_coe.mp hσ)).2
      have hτab := (mem_filter.mp (mem_coe.mp hτ)).2
      have hb' := congrFun he b
      simp only [Function.update_of_ne hba] at hb'
      funext v
      by_cases hva : v = a
      · rw [hva, hσab, hτab, hb']
      · have := congrFun he v
        simpa [Function.update_of_ne hva] using this
  have h2 : (zset (H.deleteEdges {s(a, b)}) L ∅).filter (fun σ => ¬ σ a = σ b) ⊆ zset H L ∅ := by
    intro σ hσ
    obtain ⟨hσF, hσab⟩ := mem_filter.mp hσ
    obtain ⟨hσh, hσb⟩ := mem_zset.mp hσF
    refine mem_zset.mpr ⟨⟨hσh.1, fun u v huv k hu hv => ?_⟩, hσb⟩
    by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hσab (hu.trans hv.symm)
      · exact hσab (hv.trans hu.symm)
    · exact hσh.2 u v ((hFadj u v).mpr ⟨huv, he⟩) k hu hv
  have h3 := zpart_le hd hcol {a}
  unfold Zpart at h3
  rw [card_singleton, pow_one] at h3
  have h4 := card_le_card h2
  calc _ ≤ (zset H L {a}).card + (zset H L ∅).card := Nat.add_le_add h1 h4
    _ ≤ rotorK (Fintype.card V) * (zset H L ∅).card + (zset H L ∅).card := Nat.add_le_add_right h3 _
    _ = (1 + rotorK (Fintype.card V)) * (zset H L ∅).card := by ring

/-- **Optional sharpening of (7)**: `Z₀(G - S) ≤ (1 + K)^{|S|-1} Z_*`. -/
theorem zpart_deleteEdges_le_sharp (hconn : G.Connected) (hd : ∀ v, G.degree v ≤ (L v).card)
    (hunc : ¬ Colorable G univ L) {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) {e : Sym2 V}
    (he : e ∈ S) (v : V) :
    Zpart (G.deleteEdges (S : Set (Sym2 V))) L ∅ ≤
      (1 + rotorK (Fintype.card V)) ^ (S.card - 1) * Zpart G L {v} := by
  classical
  set K := rotorK (Fintype.card V)
  have key : ∀ T : Finset (Sym2 V), T ⊆ S.erase e →
      Zpart (G.deleteEdges ((insert e T : Finset (Sym2 V)) : Set (Sym2 V))) L ∅ ≤
        (1 + K) ^ T.card * Zpart (G.deleteEdges ({e} : Set (Sym2 V))) L ∅ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [insert_empty_eq, card_empty, pow_zero, one_mul]
      exact le_of_eq (zpart_congr_graph (by rw [coe_singleton]) ∅)
    | @insert f T hfT ih =>
      intro hsub
      have hfS : f ∈ S.erase e := hsub (mem_insert_self f T)
      obtain ⟨hfe, hfS'⟩ := mem_erase.mp hfS
      have ih' := ih (fun x hx => hsub (mem_insert_of_mem hx))
      set H := G.deleteEdges ((insert e T : Finset (Sym2 V)) : Set (Sym2 V)) with hH
      have hHsub : insert e T ⊆ G.edgeFinset := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hS he
        · exact hS (mem_erase.mp (hsub (mem_insert_of_mem hx))).2
      have hHcol : Colorable H univ L :=
        colorable_deleteEdges hconn hd hHsub (insert_nonempty _ _)
      have hHd : ∀ v, H.degree v ≤ (L v).card := degree_deleteEdges_le hd _
      induction f using Sym2.ind with
      | _ a b =>
      have hGab : G.Adj a b := adj_of_mem_edgeFinset hS hfS'
      have hHab : H.Adj a b := by
        rw [hH, SimpleGraph.deleteEdges_adj]
        refine ⟨hGab, fun h => ?_⟩
        rcases mem_insert.mp (mem_coe.mp h) with h' | h'
        · exact hfe h'
        · exact hfT h'
      have heq : G.deleteEdges ((insert e (insert s(a, b) T) : Finset (Sym2 V)) : Set (Sym2 V)) =
          H.deleteEdges {s(a, b)} := by
        rw [hH, SimpleGraph.deleteEdges_deleteEdges]
        congr 1
        ext x
        simp only [coe_insert, Set.mem_insert_iff, mem_coe, Set.mem_union,
          Set.mem_singleton_iff]
        tauto
      rw [zpart_congr_graph heq, card_insert_of_notMem hfT, pow_succ]
      calc Zpart (H.deleteEdges {s(a, b)}) L ∅ ≤ (1 + K) * Zpart H L ∅ :=
            zpart_deleteEdge_le hHd hHcol hHab
        _ ≤ (1 + K) * ((1 + K) ^ T.card * Zpart (G.deleteEdges ({e} : Set (Sym2 V))) L ∅) :=
            Nat.mul_le_mul_left _ ih'
        _ = _ := by ring
  have h := key (S.erase e) subset_rfl
  rw [insert_erase he, card_erase_of_mem he] at h
  have hZ : Zpart (G.deleteEdges ({e} : Set (Sym2 V))) L ∅ = Zpart G L {v} := by
    induction e using Sym2.ind with
    | _ i j =>
    have hij : G.Adj i j := adj_of_mem_edgeFinset hS he
    rw [← zpart_vertex_eq_edge hd hunc hij, zpart_vertex_const hconn hd hunc i v]
  rw [hZ] at h
  exact h

end Potts.Rotor
