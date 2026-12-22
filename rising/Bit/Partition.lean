import Bit.Params
import Bit.Decide

/-! Finite searches and exact rational comparisons for the decomposition.
An explicit list of vertices is used for each positivity test. -/
open Potts Potts.Counting Potts.Final Finset
namespace Bit
set_option linter.unusedSectionVars false
open Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ)
    (β : Sym2 V → ℚ) (ε : ℚ)

def tiny (b : ℚ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ β s(u,v) < b
  symm := ⟨fun u v h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (b : ℚ) : DecidableRel (tiny G β b).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ β s(u,v) < b) Iff.rfl

def tightSite (b : ℚ) (i : V) : Prop :=
  (A i).card = (tiny G β b).degree i

instance (b : ℚ) (i : V) : Decidable (tightSite G A β b i) := by
  unfold tightSite
  infer_instance

def isolatedPart (b : ℚ) (i : V) : Bool :=
  decide (∀ j ∈ reach (tiny G β b) univ i, tightSite G A β b j)

def dropEdges (b : ℚ) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => b ≤ β e ∧ ∃ i ∈ e, tightSite G A β b i)

lemma tiny_eq (b : ℚ) : tiny G β b = tinyGraph G (betaR β) b := by
  ext u v
  change G.Adj u v ∧ β s(u,v) < b ↔ G.Adj u v ∧ (β s(u,v) : ℝ) < (b : ℝ)
  simp

lemma tight_iff (b : ℚ) (i : V) : tightSite G A β b i ↔ Tight G (betaR β) b A i := by
  unfold tightSite Tight tinyDeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree]
  have he : (tiny G β b).neighborFinset i = (tinyGraph G (betaR β) b).neighborFinset i := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset,tiny_eq]
  rw [he]

lemma isolated_iff (b : ℚ) (i : V) :
    isolatedPart G A β b i = true ↔ AllTight G (betaR β) b A i := by
  simp only [isolatedPart,decide_eq_true_eq,reach_eq_comp,Rotor.mem_comp,tiny_eq,
    tight_iff,AllTight]

lemma drop_eq (b : ℚ) :
    dropEdges G A β b = removedEdges G (betaR β) b A := by
  ext e
  simp only [dropEdges,removedEdges,mem_filter,tight_iff]
  simp [betaR]

def enum (e : V ≃ Fin (Fintype.card V)) := (List.finRange _).map e.symm

lemma enum_mem (e : V ≃ Fin (Fintype.card V)) (i : V) : i ∈ enum e :=
  List.mem_map.mpr ⟨e i,List.mem_finRange _,e.symm_apply_apply _⟩

lemma enum_nodup (e : V ≃ Fin (Fintype.card V)) : (enum e).Nodup :=
  (List.nodup_finRange _).map e.symm.injective

def query (e : V ≃ Fin (Fintype.card V)) := test G (enum e) A

theorem query_spec (e : V ≃ Fin (Fintype.card V)) (hd : ∀ i, G.degree i ≤ (A i).card) :
    query G A e = Rotor.rotorTest G A ∧
      calls G (enum e) A ≤ Fintype.card V * (2*Fintype.card V+1) := by
  simpa only [query,enum,List.length_map,List.length_finRange] using
    test_iff (enum_mem e) (enum_nodup e) hd

noncomputable def decideLists := query G A (Fintype.equivFin V)

theorem zero_ok {G : SimpleGraph V} [DecidableRel G.Adj] {A : V → Finset ℕ} {β : Sym2 V → ℚ}
    (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1-β e) ≤ ((A i).card:ℚ)) :
    decideLists (zeroGraph G β) A = Rotor.rotorTest (zeroGraph G β) A :=
  (query_spec _ _ _ (zeroGraph_degree_le hb hs)).1

theorem component_ok (c : TComp G A β ε) :
    decideLists c.toSimpleGraph (cList G A β ε c) =
      Rotor.rotorTest c.toSimpleGraph (cList G A β ε c) :=
  (query_spec _ _ _ (fun u => (cGraph_degree_eq c u).le)).1

end Bit
