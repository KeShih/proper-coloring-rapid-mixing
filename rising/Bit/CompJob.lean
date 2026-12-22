import Bit.PartJob
import Bit.SolveJob

/-! One tight component. The branch is selected by the bounded decision
algorithm, and every candidate edge is charged in the fallback sum. -/
open Finset Potts Potts.Counting Potts.Final
noncomputable section
namespace Bit.Work
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

def checkJob := queryJob G (Bit.enum (Fintype.equivFin V)) A

lemma check_out : (checkJob G A).out = decideLists G A := by
  exact query_out _ _ _ (enum_mem _)

def compJob (c : TComp G A β ε)
    (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool) :=
  (checkJob c.toSimpleGraph (cList G A β ε c)).next fun b =>
    if b then wholeJob G A p β ε δ c (ws none)
    else (table (fun j => weightedJob G A p β ε δ c j (ws (some j)))).next (total univ)

lemma comp_out (c : TComp G A β ε)
    (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool) :
    (compJob G A p β ε δ c ws).out = qCompEst G A p β ε δ c ws := by
  unfold compJob qCompEst
  rw [out_next,check_out]
  split
  · exact whole_out .. 
  · simp only [out_next,total_out,out_table,weighted_out]

def fallbackCost (N E D K : ℕ) :=
  N*(weightedCost N E D K+1) + reduceCost N (weightWidth N K + estimateWidth N E K)

def compCost (N E D K : ℕ) :=
  queryCost N + (partCost N E D K + fallbackCost N E D K)

variable {G A p β ε δ} {N E D K : ℕ}

lemma check_ticks (hn : Fintype.card V ≤ N) (hl : ∀ i, (A i).card ≤ N)
    (hd : ∀ i, G.degree i ≤ (A i).card) : (checkJob G A).ticks ≤ queryCost N :=
  query_ticks _ _ _ (enum_mem _) (enum_nodup _) hn hl hd

lemma comp_ticks (h : Control G p ε δ N E D) (ha : ∀ v, A v ⊆ range p)
    (he : Fits K ε) (hb : ∀ e, Fits K (β e))
    (c : TComp G A β ε) (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool) :
    (compJob G A p β ε δ c ws).ticks ≤ compCost N E D K := by
  have hm : G.edgeFinset.card ≤ N := by have := h.size; omega
  have hj : Fintype.card (Fin c.toSimpleGraph.edgeFinset.card) ≤ N := by
    rw [Fintype.card_fin]; exact (cGraph_card_edges_le c).trans hm
  have hp : p ≤ N := by have := h.size; omega
  apply next_bound
  · apply check_ticks (h.whole c).hn _ (fun u => (cGraph_degree_eq c u).le)
    exact fun u => (card_le_card (cList_subset ha c u)).trans ((card_range _).le.trans hp)
  split
  · exact (whole_ticks h he hb c _).trans (Nat.le_add_right ..)
  · apply le_trans _ (Nat.le_add_left ..)
    apply next_bound
    · exact table_bound hj (fun j => weighted_ticks h he hb c j _)
    apply total_ticks (card_univ.le.trans hj)
    intro j _
    simp only [out_table,weighted_out]
    exact (weight_fits hb hm c j).mul (peelEst_fits h he c j _)

end Bit.Work
