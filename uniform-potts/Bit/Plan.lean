import Bit.DecomposeJob
import Bit.Encoding
import Bit.DrawJob

/-! Build and deduplicate the tables for all the retained subproblems.
The residual graph, the tight subgraph and a graph with one edge
peeled have adjacency tests on stored masks. Preparing each table by
scanning all vertex pairs and the earlier-edge prefix is charged here. -/
open Finset Potts Potts.Final
namespace Bit.Work
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : V → Finset ℕ) (p : ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

def rankJob :=
  let names := step (nameSet A) (4*((∑ i, (A i).card) + Fintype.card V + 1)^2)
  names.next fun U => table fun i =>
    step ((A i).image (fun c => (U.filter (· < c)).card))
      ((A i).card*(4*U.card+2*(A i).card+4))

lemma rank_out : (rankJob A).out = namesList A := rfl

def rankCost (N : ℕ) := 4*(N+N+1)^2 + N*(N*(4*N+2*N+4)+1)

lemma rank_ticks {N : ℕ} (hn : Fintype.card V ≤ N) (hl : ∑ i, (A i).card ≤ N) :
    (rankJob A).ticks ≤ rankCost N := by
  have hc := (card_nameSet_le A).trans hl
  apply next_bound
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.add_le_add hl hn)) _)
  apply table_bound hn
  intro i
  have hi := (single_le_sum (f := fun v => (A v).card) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans hl
  exact Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ hi)) _)

/-- Copy graph, list and edge-prefix masks and the scalar parameters
for a subinstance, including the offset used to address its tape. -/
def setup (n m p : ℕ) := 512*(n*n+n*(p+1)+1)*(m+1)

def prepare :=
  let n := Fintype.card V
  let m := G.edgeFinset.card
  let h := etaQ G ε
  (tightJob G A β h).next fun _ =>
    (deletedJob G A β h).next fun _ =>
    (componentRows (tG G A β ε)).next fun _ =>
    table fun s : Sub G A β ε =>
      step (subLen G A p β ε δ s)
        (setup n m p +
          (match s with
          | none => planCost (Sampling.labelBits p (Fintype.card (RP G A β ε)))
              (places (Fintype.card (RP G A β ε))
                (Counting.remGraph G (betaR β) h A).edgeFinset.card p
                (lamR G A β ε) (accQ V ε)) (rounds (failQ G A β ε δ))
          | some ⟨c,j⟩ => planCost (Sampling.labelBits p (Fintype.card c))
              (places (Fintype.card c) (match j with
                | none => c.toSimpleGraph.edgeFinset.card
                | some i => (peelGraph c.toSimpleGraph i).edgeFinset.card)
                p (lamC G A β ε c) (accQ V ε)) (rounds (failQ G A β ε δ))))

lemma prepare_out : (prepare G A p β ε δ).out = subLen G A p β ε δ := rfl

def prepareCost (N E D : ℕ) :=
  tightCost N + (deletedCost N + (rowsCost N +
    subBound N * (setup N N N + planCost (pairBound N) (precisionBound N E) (batchBound N D)+1)))

variable {G A p β ε δ} {N E D : ℕ}

lemma plan_bound {n m p : ℕ} {l e d : ℚ} (h : Limits n m p N E D l e d) :
    planCost (Sampling.labelBits p n) (places n m p l e) (rounds d) ≤
      planCost (pairBound N) (precisionBound N E) (batchBound N D) := by
  have := h.labels
  have := h.prec
  have := h.hd
  unfold planCost
  omega

lemma prepare_ticks (h : Control G p ε δ N E D) :
    (prepare G A p β ε δ).ticks ≤ prepareCost N E D := by
  have hc := h.size
  have hn : Fintype.card V ≤ N := by omega
  have hm : G.edgeFinset.card ≤ N := by omega
  have hp : p ≤ N := by omega
  have ht : Fintype.card (TP G A β ε) ≤ N :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hn
  apply next_bound (tight_ticks _ _ _ _ hn)
  apply next_bound (deleted_ticks _ _ _ _ hn hm)
  apply next_bound (rows_ticks _ ht)
  apply table_bound h.parts
  intro s
  apply Nat.add_le_add
  · unfold setup
    gcongr
  · rcases s with _|⟨c,_|j⟩
    · exact plan_bound (h.rem (A := A) (β := β))
    · exact plan_bound (h.whole c)
    · exact plan_bound (h.peel c j)
end
end Bit.Work
