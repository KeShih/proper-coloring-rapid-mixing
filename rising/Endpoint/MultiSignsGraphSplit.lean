import Endpoint.DoubleConnected
import Endpoint.Contract

/-! # Components of the expansion of a contracted tree -/

open Finset

namespace Endpoint.Multi

variable {V : Type*}

/-- The component of a specified vertex is closed under all edges within the given set. -/
private lemma component_in (G : SimpleGraph V) (s : Finset V) {x : V} (hx : x ∈ s) :
    ∃ A : Finset V, A ⊆ s ∧ x ∈ A ∧ (G.induce (↑A : Set V)).Connected ∧
      ∀ i ∈ A, ∀ j ∈ s, G.Adj i j → j ∈ A := by
  classical
  let P (j : V) := ∀ Q : V → Prop, Q x →
    (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → Q u → Q v) → Q j
  let A := s.filter P
  have hxA : x ∈ A := mem_filter.mpr ⟨hx, fun _ h _ => h⟩
  have hs : A ⊆ s := filter_subset _ _
  have hc : ∀ i ∈ A, ∀ j ∈ s, G.Adj i j → j ∈ A := by
    intro i hi j hj hij
    exact mem_filter.mpr ⟨hj, fun Q hQ h =>
      h i (hs hi) j hj hij ((mem_filter.mp hi).2 Q hQ h)⟩
  refine ⟨A,hs,hxA,(connected_iff_closed G A).mpr ⟨⟨x,hxA⟩,?_⟩,hc⟩
  intro Q hQ i hi j hj hQi
  have root : Q x := by
    by_contra hn
    refine (mem_filter.mp hi).2 (fun k => k ∈ A ∧ ¬ Q k) ⟨hxA,hn⟩ ?_ |>.2 hQi
    intro u _ v hv huv hu
    have hv' := hc u hu.1 v hv huv
    exact ⟨hv', fun h => hu.2 (hQ v hv' u hu.1 huv.symm h)⟩
  apply And.right (a := j ∈ A)
  apply (mem_filter.mp hj).2 (fun k => k ∈ A ∧ Q k) ⟨hxA,root⟩
  intro u _ v hv huv hu
  have hv' := hc u hu.1 v hv huv
  exact ⟨hv', hQ u hu.1 v hv' huv hu.2⟩

variable [Fintype V] [DecidableEq V] {M : Multi V} {x y : V}

private lemma cover_expand (h : x ≠ y) (hxy : ¬ M.support.Adj x y)
    (d : Finset {i : V // i ≠ y}) (hz : (⟨x,h⟩ : {i : V // i ≠ y}) ∈ d)
    (hd : (M.contract h hxy).Tree d) {S : Finset V} (hx : x ∈ S) (hy : y ∈ S)
    (hc : ∀ i ∈ S, ∀ j ∈ expand h d, M.support.Adj i j → j ∈ S) :
    expand h d ⊆ S := by
  let P (u : {i : V // i ≠ y}) := ∀ i ∈ mergeFiber h u, i ∈ S
  have hroot : P ⟨x,h⟩ := by
    intro i hi
    simp only [mergeFiber_eq, if_true, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  have hstep : ∀ u ∈ d, ∀ w ∈ d, (M.contract h hxy).support.Adj u w → P u → P w := by
    intro u _ w hw hu hp
    obtain ⟨i,hi,j,hj,hij⟩ := (M.adj_contract h hxy u w).mp hu
    by_cases he : w.val = x
    · rw [show w = ⟨x,h⟩ from Subtype.ext he]
      exact hroot
    have hj' : j ∈ expand h d := by
      rw [mem_expand, (mem_mergeFiber ..).mp hj]
      exact hw
    have hjS := hc i (hp i hi) j hj' hij
    intro k hk
    simp only [mergeFiber_eq, if_neg he, mem_singleton] at hj hk
    rw [hk, ← hj]
    exact hjS
  intro i hi
  exact (connected_iff_closed _ d).mp hd.1 |>.2 P hstep _ hz _ ((mem_expand ..).mp hi)
    hroot i (by simp)

/-- Expanding the merged vertex in a contracted tree produces exactly two
components, with one endpoint in each. -/
theorem split_connected (h : x ≠ y) (hxy : ¬ M.support.Adj x y)
    (d : Finset {i : V // i ≠ y}) (hz : (⟨x,h⟩ : {i : V // i ≠ y}) ∈ d)
    (hd : (M.contract h hxy).Tree d) :
    ∃ A B : Finset V, x ∈ A ∧ y ∈ B ∧ expand h d = A ∪ B ∧ Disjoint A B ∧
      (M.support.induce (↑A : Set V)).Connected ∧ (M.support.induce (↑B : Set V)).Connected ∧
      ∀ i ∈ A, ∀ j ∈ B, ¬ M.support.Adj i j := by
  have hx : x ∈ expand h d := by simp [hz]
  have hy : y ∈ expand h d := by simp [hz]
  obtain ⟨A,hA,hxA,hcA,hsA⟩ := component_in M.support _ hx
  obtain ⟨B,hB,hyB,hcB,hsB⟩ := component_in M.support _ hy
  have hne : y ∉ A := by
    intro he
    have hfull := Subset.antisymm hA (cover_expand h hxy d hz hd hxA he hsA)
    rw [hfull] at hcA
    have hv : Nat.card (↑(expand h d) : Set V) = (expand h d).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_coe _
    have hbound := hcA.card_vert_le_card_edgeSet_add_one
    rw [hv, card_expand, if_pos hz] at hbound
    have hcount := hd.2
    rw [twiceEdges_contract, twiceEdges_eq] at hcount
    omega
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr fun i hi hj => hne ?_
    exact (connected_iff_closed M.support B).mp hcB |>.2 (fun j => j ∈ A)
      (fun u _ v hv huv hu => hsA u hu v (hB hv) huv) i hj y hyB hi
  refine ⟨A,B,hxA,hyB,?_,hdis,hcA,hcB,?_⟩
  · refine Subset.antisymm ?_ (union_subset hA hB)
    apply cover_expand h hxy d hz hd (mem_union_left _ hxA) (mem_union_right _ hyB)
    intro i hi j hj hij
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (hsA i hi j hj hij)
    · exact mem_union_right _ (hsB i hi j hj hij)
  · intro i hi j hj hij
    exact disjoint_left.mp hdis (hsA i hi j (hB hj) hij) hj

end Endpoint.Multi
