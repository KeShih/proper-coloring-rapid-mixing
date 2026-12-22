import Bit.Reach
import Endpoint.Cubes

/-! Recognizing an active tree by one breadth-first search and one edge count. -/
open Finset Potts.Rotor Endpoint.Pinning.Cube
namespace Bit.Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U D : Finset V} {r i j : V}

lemma reach_closed (hi : i ∈ reach G U r) (hj : j ∈ U) (h : G.Adj i j) :
    j ∈ reach G U r := by
  obtain ⟨q,hq⟩ := mem_reach.mp hi
  exact mem_reach.mpr ⟨_,hq.append ((IsWalk.single hj).cons h hq.end_mem_set)⟩

lemma reach_min (hr : r ∈ D)
    (hc : ∀ i ∈ D, ∀ j ∈ U, G.Adj i j → j ∈ D) : reach G U r ⊆ D := by
  suffices h : ∀ n, ball G U r n ⊆ D from h _
  intro n
  induction n with
  | zero =>
    by_cases hu : r ∈ U <;> simp [ball,hu,hr]
  | succ n ih =>
    intro i hi
    obtain ⟨hu,hi|⟨j,hj,hij⟩⟩ := mem_filter.mp hi
    · exact ih hi
    · exact hc j (ih hj) i hu hij.symm

lemma reach_conn (hr : r ∈ U) :
    (G.induce (↑(reach G U r) : Set V)).Connected := by
  let R := (↑(reach G U r) : Set V)
  let o : R := ⟨r,reach_self hr⟩
  have h : ∀ n, ∀ v : R, v.val ∈ ball G U r n → (G.induce R).Reachable o v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have he : v = o := Subtype.ext (by change v.val = r; simpa [ball,hr] using hv)
      rw [he]
    | succ n ih =>
      intro v hv
      obtain ⟨_,hi|⟨j,hj,hij⟩⟩ := mem_filter.mp hv
      · exact ih _ hi
      have hjR : j ∈ R := reach_closed v.property (ball_sub _ _ hj) hij
      exact (ih ⟨j,hjR⟩ hj).trans (SimpleGraph.Adj.reachable hij.symm)
  exact { preconnected := fun i j => (h U.card i i.property).symm.trans (h U.card j j.property)
          nonempty := ⟨o⟩ }

lemma conn_reach (hc : (G.induce (↑D : Set V)).Connected)
    (hr : r ∈ D) (hu : D ⊆ U) : D ⊆ reach G U r := by
  intro j hj
  let S := (↑D : Set V)
  have h : Relation.ReflTransGen (G.induce S).Adj (⟨r,hr⟩ : S) (⟨j,hj⟩ : S) :=
    (SimpleGraph.reachable_iff_reflTransGen ..).mp (hc.preconnected _ _)
  suffices aux : ∀ v : S, Relation.ReflTransGen (G.induce S).Adj (⟨r,hr⟩ : S) v →
      (v : V) ∈ reach G U r from aux _ h
  intro v hv
  induction hv with
  | refl => exact reach_self (hu hr)
  | @tail u v _ huv ih => exact reach_closed ih (hu v.property) huv

variable (x : V → ℕ) (a b : ℕ)
def pairSet := univ.filter (fun i => x i = a ∨ x i = b)

variable {x a b} {L : V → Finset ℕ}

lemma active_reach (h : Active G L univ x a b D) (hi : i ∈ D) :
    D = reach G (pairSet x a b) i := by
  exact Subset.antisymm
    (conn_reach h.2.1.connected hi (fun v hv => mem_filter.mpr ⟨mem_univ _,(h.2.2.1 _ hv).1⟩))
    (reach_min hi fun u hu v hv huv => h.2.2.2 _ hu _ huv (mem_filter.mp hv).2)

lemma tree_iff (hr : r ∈ U) (he : D = reach G U r) :
    (G.induce (↑D : Set V)).IsTree ↔
    (G.induce (↑D : Set V)).edgeFinset.card + 1 = D.card := by
  subst D
  rw [SimpleGraph.isTree_iff_connected_and_card,and_iff_right (reach_conn hr),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  have hv : Fintype.card (↑(reach G U r) : Set V) = (reach G U r).card := Fintype.card_coe _
  rw [hv]

end Bit.Decision
