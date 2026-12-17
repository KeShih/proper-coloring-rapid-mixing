import Bit.DrawJob
import Bit.WeightJob
import Bit.ResultWidth
/-! Costs of the single estimates entering the remainder, the direct
component branch and the peeled-edge sum. -/
open Finset Potts Potts.Counting Potts.Final
noncomputable section
namespace Bit.Work
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

def remJob (w : Fin (subLen G A p β ε δ none) → Bool) : Job ℚ :=
  factorJob (remGraph G (betaR β) (etaR G ε) A) (qRem G A β ε)
    (remList G (betaR β) (etaR G ε) A) p (lamR G A β ε) (accQ V ε) (failQ G A β ε δ) w

def wholeJob (c : TComp G A β ε) (w : Fin (subLen G A p β ε δ (some ⟨c, none⟩)) → Bool) : Job ℚ :=
  factorJob c.toSimpleGraph (qComp G A β ε c) (cList G A β ε c) p (lamC G A β ε c) (accQ V ε)
    (failQ G A β ε δ) w

def peelJob (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c, some j⟩)) → Bool) : Job ℚ :=
  factorJob (peelGraph c.toSimpleGraph j) (qPeel G A β ε c j)
    (cList G A β ε c) p (lamC G A β ε c) (accQ V ε) (failQ G A β ε δ) w


def weightedJob (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c,some j⟩)) → Bool) :=
  (weightJob G A β ε c j).next fun u =>
  (peelJob G A p β ε δ c j w).next (times u)

lemma rem_out (w : Fin (subLen G A p β ε δ none) → Bool) :
    (remJob G A p β ε δ w).out = qRemEst G A p β ε δ w := factor_out _ _ _ _ _ _ _ w

lemma whole_out (c : TComp G A β ε) (w : Fin (subLen G A p β ε δ (some ⟨c,none⟩)) → Bool) :
    (wholeJob G A p β ε δ c w).out = qWholeEst G A p β ε δ c w := factor_out _ _ _ _ _ _ _ w

lemma peel_out (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c,some j⟩)) → Bool) :
    (peelJob G A p β ε δ c j w).out = qPeelEst G A p β ε δ c j w :=
  factor_out _ _ _ _ _ _ _ w

lemma weighted_out (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c,some j⟩)) → Bool) :
    (weightedJob G A p β ε δ c j w).out =
    qWeight G A β ε c j * qPeelEst G A p β ε δ c j w := by
  simp only [weightedJob,out_next,weight_out,peel_out,times,binaryOp,out_step]

def partCost (N E D K : ℕ) := factorCost N E D (parameterWidth N K)
def weightedCost (N E D K : ℕ) :=
  weightCost N K + (partCost N E D K + fee (weightWidth N K+estimateWidth N E K+1))

variable {G A p β ε δ} {N E D K : ℕ}
lemma parameter_large (N K : ℕ) : K ≤ parameterWidth N K := by unfold parameterWidth; omega

theorem rem_ticks (h : Control G p ε δ N E D) (he : Fits K ε) (hb : ∀ e, Fits K (β e))
    (w : Fin (subLen G A p β ε δ none) → Bool) :
    (remJob G A p β ε δ w).ticks ≤ partCost N E D K :=
  factor_ticks _ _ _ _ _ _ _ h.rem (width_rem h he)
    (fun f => (rem_fits hb f).mono (parameter_large N K)) w

theorem whole_ticks (h : Control G p ε δ N E D) (he : Fits K ε) (hb : ∀ e, Fits K (β e)) (c : TComp G A β ε)
    (w : Fin (subLen G A p β ε δ (some ⟨c,none⟩)) → Bool) :
    (wholeJob G A p β ε δ c w).ticks ≤ partCost N E D K :=
  factor_ticks _ _ _ _ _ _ _ (h.whole c) (width_comp h he c)
    (fun f => (comp_fits hb c f).mono (parameter_large N K)) w

theorem peel_ticks (h : Control G p ε δ N E D) (he : Fits K ε) (hb : ∀ e, Fits K (β e)) (c : TComp G A β ε)
    (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c,some j⟩)) → Bool) :
    (peelJob G A p β ε δ c j w).ticks ≤ partCost N E D K :=
  factor_ticks _ _ _ _ _ _ _ (h.peel c j) (width_comp h he c)
    (fun f => (peel_fits hb c j f).mono (parameter_large N K)) w


theorem weighted_ticks (h : Control G p ε δ N E D) (he : Fits K ε) (hb : ∀ e, Fits K (β e))
    (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c,some j⟩)) → Bool) :
    (weightedJob G A p β ε δ c j w).ticks ≤ weightedCost N E D K := by
  have hm : G.edgeFinset.card ≤ N := by have := h.size; omega
  apply next_bound (weight_ticks _ _ _ _ c j hb hm)
  apply next_bound (peel_ticks h he hb c j w)
  rw [weight_out,peel_out]
  exact binaryOp_ticks _ (weight_fits hb hm c j) (peelEst_fits h he c j w)

end Bit.Work
