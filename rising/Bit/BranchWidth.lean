import Bit.Encoding
import Thermal.Exceptions
/-! Input-size accounting for an exceptional assignment. -/
open Finset Potts Potts.Final Thermal.Exceptions
namespace Bit
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (L : V → Finset ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

def branchN (N : ℕ) := N*(N+1) + N + N*(N+1)*(N+1) + 2

def branchK (K r : ℕ) := K + r + 1

lemma copy_size (d : Branch S L) :
    listSize (splitGraph G S) (splitList S L d.val) ≤ branchN (listSize G L) := by
  let N := listSize G L
  have hn : Fintype.card V ≤ N := by unfold N listSize; omega
  have hm : G.edgeFinset.card ≤ N := by unfold N listSize; omega
  have hc : Fintype.card (Copy V) ≤ N*(N+1) := by
    rw [Fintype.card_prod,Fintype.card_option]
    gcongr
  have hi (v : V) : (L v).card ≤ N := by
    apply (single_le_sum (f := fun v => (L v).card) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
    unfold N listSize
    omega
  have hL (u : Copy V) : (splitList S L d.val u).card ≤ N+1 := by
    unfold splitList
    split_ifs
    · simp
    · exact (hi _).trans (Nat.le_succ _)
    · simp
  have hl : (∑ u, (splitList S L d.val u).card) ≤ N*(N+1)*(N+1) := by
    apply (sum_le_sum (fun u _ => hL u)).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  unfold listSize
  rw [edge_count]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hc hm) hl) _

lemma copy_width :
    dataWidth (splitGraph G S) (splitFactor β) ε (splitError S L δ) ≤
      branchK (dataWidth G β ε δ) (Fintype.card (Branch S L)) := by
  have h : (∑ e ∈ (splitGraph G S).edgeFinset, height (splitFactor β e)) =
      ∑ e ∈ G.edgeFinset, height (β e) := by
    refine sum_bij (fun e _ => e.map Prod.fst) (fun e he => project_mem G S he) ?_ ?_ ?_
    · intro a ha b hb h
      exact (lift_project G S ha).symm.trans ((congrArg (liftEdge S) h).trans (lift_project G S hb))
    · exact fun e he => ⟨liftEdge S e,lift_mem G S he,project_lift S e⟩
    · exact fun _ _ => rfl
  have hh : Fits (height δ + (Fintype.card (Branch S L)+1)) (splitError S L δ) := by
    exact (Fits.input _).div ((Fits.nat _).add Fits.one)
  have hle : height (splitError S L δ) ≤ height δ + (Fintype.card (Branch S L)+1) :=
    Nat.clog_le_of_le_pow (max_le hh.1 hh.2)
  unfold dataWidth branchK
  rw [h]
  omega
end Bit
