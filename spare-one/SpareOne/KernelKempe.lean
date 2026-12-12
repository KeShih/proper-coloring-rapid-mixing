import SpareOne.KernelDegree

/-! # Recovery of a tree flip from a changed vertex and its target color -/

open Finset Endpoint.Pinning ColoringFiveQuarters

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {x y : V → ℕ}

/-- The changed set is the entire two-color connected component.
Properness at both ends prevents any two-color edge from crossing its boundary. -/
theorem treeFlip_cluster (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (h : TreeFlip G univ x y) {i : V} (hi : x i ≠ y i) :
    kempeCluster G x i (y i) = changed univ x y := by
  have hi' : i ∈ changed univ x y := mem_filter.mpr ⟨mem_univ _, hi⟩
  ext j
  rw [mem_kempeCluster_iff]
  constructor
  · intro hj
    have path := (SimpleGraph.reachable_iff_reflTransGen ..).mp hj
    clear hj
    induction path with
    | refl => exact hi'
    | @tail a b _ hab ih =>
      have hx' := ((mem_Ω_iff G L x).mp hx).2 a b hab.1
      have hy' := ((mem_Ω_iff G L y).mp hy).2 a b hab.1
      refine mem_filter.mpr ⟨mem_univ b, ?_⟩
      intro he
      rcases h.2 i hi' a ih with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
        rcases hab.2.2 with hb | hb
      · exact hx' (ha.trans hb.symm)
      · exact hy' (ha'.trans (hb.symm.trans he))
      · exact hy' (ha'.trans (hb.symm.trans he))
      · exact hx' (ha.trans hb.symm)
  · intro hj
    let D := (↑(changed univ x y) : Set V)
    have col (a : D) : x a = x i ∨ x a = y i :=
      (h.2 i hi' a a.property).imp And.left And.left
    have path : Relation.ReflTransGen (G.induce D).Adj (⟨i, hi'⟩ : D) (⟨j, hj⟩ : D) :=
      (SimpleGraph.reachable_iff_reflTransGen ..).mp (h.1.connected.preconnected _ _)
    suffices hp : ∀ b : D, Relation.ReflTransGen (G.induce D).Adj (⟨i, hi'⟩ : D) b →
        (kempeGraph G x (x i) (y i)).Reachable i b from hp _ path
    intro b hb
    induction hb with
    | refl => exact SimpleGraph.Reachable.refl i
    | @tail a b _ hab ih =>
      exact ih.trans (SimpleGraph.Adj.reachable ⟨hab, col a, col b⟩)

/-- Any changed vertex and its new color recover the specified endpoint by a Kempe flip. -/
theorem treeFlip_kempe (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (h : TreeFlip G univ x y) {i : V} (hi : x i ≠ y i) :
    kempeFlip G x i (y i) = y := by
  funext j
  unfold kempeFlip
  rw [treeFlip_cluster hx hy h hi]
  by_cases hj : j ∈ changed univ x y
  · rw [if_pos hj]
    rcases h.2 i (mem_filter.mpr ⟨mem_univ _, hi⟩) j hj with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [if_pos ha, hb]
    · rw [if_neg (ha ▸ hi.symm), hb]
  · rw [if_neg hj]
    exact of_not_not fun hne => hj (mem_filter.mpr ⟨mem_univ _, hne⟩)

end SpareOne
