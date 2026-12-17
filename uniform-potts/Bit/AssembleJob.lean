import Bit.CompJob
import Bit.Plan
/-! Assembly, including the global exact zero test. -/
namespace Bit.Work
open Finset Potts Potts.Counting Potts.Final
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : V → Finset ℕ) (p : ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

/-- Evaluate all component estimates once before forming their product. -/
def directJob (w : Wire.Bits (finalLen G A p β ε δ)) :=
  let part := splitTape (subLen G A p β ε δ) w
  (remJob G A p β ε δ (part none)).next fun z =>
    (table fun c => compJob G A p β ε δ c (fun j => part (some ⟨c,j⟩))).next fun a =>
      (product univ a).next (times z)

def job (w : Wire.Bits (finalLen G A p β ε δ)) :=
  let prep := prepare G A p β ε δ
  (prep.next fun _ =>
    (checkJob (zeroGraph G β) A).next fun ok =>
    if ok then directJob G A p β ε δ w else step (0:ℚ) 1).pad
      (8*Fintype.card V^2 + 4*finalLen G A p β ε δ + 4)

lemma job_out (w : Wire.Bits (finalLen G A p β ε δ)) :
    (job G A p β ε δ w).out = qFinal G A p β ε δ w := by
  simp only [job,out_pad,out_next,check_out,qFinal]
  split
  · simp only [directJob,out_next,rem_out,out_table,comp_out,product_out,times,binaryOp,out_step]
  · rfl

def directCost (N E D K : ℕ) :=
  partCost N E D K + (N*(compCost N E D K+1) +
    (reduceCost N (compWidth N E K) +
      fee (estimateWidth N E K + N*compWidth N E K + 1)))

def jobCost (N E D K : ℕ) :=
  prepareCost N E D + (queryCost N + (directCost N E D K+1)) +
    (8*N^2 + 4*tapeBound N E D + 4)

variable {G A p β ε δ} {N E D K : ℕ}

lemma direct_ticks (h : Control G p ε δ N E D) (ha : ∀ v, A v ⊆ range p)
    (he : Fits K ε) (hb : ∀ e, Fits K (β e))
    (w : Wire.Bits (finalLen G A p β ε δ)) :
    (directJob G A p β ε δ w).ticks ≤ directCost N E D K := by
  have hn : Fintype.card (TComp G A β ε) ≤ N := card_TComp_le.trans (by have := h.size; omega)
  have hu := card_univ.le.trans hn
  apply next_bound
  · exact rem_ticks h he hb _
  apply next_bound
  · exact table_bound hn (fun c => comp_ticks h ha he hb c _)
  simp only [out_table,comp_out,rem_out]
  apply next_bound
  · exact product_ticks hu (fun c _ => compEst_fits h he hb c _)
  rw [product_out]
  exact binaryOp_ticks _ (remEst_fits h he _)
    ((Fits.prod _ _ (fun c _ => compEst_fits h he hb c _)).mono (Nat.mul_le_mul_right _ hu))

lemma job_ticks (h : Control G p ε δ N E D) (ha : ∀ v, A v ⊆ range p)
    (he : Fits K ε) (hb : ∀ e, Fits K (β e))
    (hb' : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ((A i).card : ℚ))
    (w : Wire.Bits (finalLen G A p β ε δ)) :
    (job G A p β ε δ w).ticks ≤ jobCost N E D K := by
  have h1 := h.size
  have hn : Fintype.card V ≤ N := by omega
  have hp : p ≤ N := by omega
  have ht := h.tape (A := A) (β := β)
  unfold job jobCost
  apply Nat.add_le_add
  · apply next_bound (prepare_ticks h)
    apply next_bound
    · apply check_ticks hn _ (zeroGraph_degree_le hb' hs)
      exact fun i => (card_le_card (ha i)).trans ((card_range _).le.trans hp)
    split
    · exact (direct_ticks h ha he hb w).trans (Nat.le_succ _)
    · exact Nat.le_add_left _ _
  · gcongr

end
end Bit.Work
#print axioms Bit.Work.job_ticks
