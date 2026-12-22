import Bit.Sample
import Bit.QFactors
/-! Assembly by rational products and sums, using a bounded zero test. -/
open Finset Potts Potts.Counting Potts.Final
noncomputable section
namespace Bit
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

def qRemEst (w : Fin (subLen G A p β ε δ none) → Bool) : ℚ :=
  qEstimate (remGraph G (betaR β) (etaR G ε) A) (qRem G A β ε)
    (remList G (betaR β) (etaR G ε) A) p (lamR G A β ε) (accQ V ε) (failQ G A β ε δ) w

def qWholeEst (c : TComp G A β ε) (w : Fin (subLen G A p β ε δ (some ⟨c, none⟩)) → Bool) : ℚ :=
  qEstimate c.toSimpleGraph (qComp G A β ε c) (cList G A β ε c) p (lamC G A β ε c) (accQ V ε)
    (failQ G A β ε δ) w

def qPeelEst (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c, some j⟩)) → Bool) : ℚ :=
  qEstimate (peelGraph c.toSimpleGraph j) (qPeel G A β ε c j)
    (cList G A β ε c) p (lamC G A β ε c) (accQ V ε) (failQ G A β ε δ) w

def qCompEst (c : TComp G A β ε)
    (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool) : ℚ :=
  if decideLists c.toSimpleGraph (cList G A β ε c) = true then
    qWholeEst G A p β ε δ c (ws none)
  else
    ∑ j, qWeight G A β ε c j * qPeelEst G A p β ε δ c j (ws (some j))

def qFinal (w : Fin (finalLen G A p β ε δ) → Bool) : ℚ :=
  if decideLists (zeroGraph G β) A = true then
    qRemEst G A p β ε δ (splitTape (subLen G A p β ε δ) w none) *
      ∏ c : TComp G A β ε,
        qCompEst G A p β ε δ c (fun j => splitTape (subLen G A p β ε δ) w (some ⟨c, j⟩))
  else 0



lemma remEst_cast (w : Fin (subLen G A p β ε δ none) → Bool) :
    (qRemEst G A p β ε δ w:ℝ) = remEst G A p β ε δ w := by
  unfold qRemEst remEst
  rw [← rem_cast]
  exact qEstimate_cast _ _ _ _ _ _ _ w

lemma wholeEst_cast (c : TComp G A β ε) (w : Fin (subLen G A p β ε δ (some ⟨c, none⟩)) → Bool) :
    (qWholeEst G A p β ε δ c w:ℝ) = wholeEst G A p β ε δ c w := by
  unfold qWholeEst wholeEst
  exact qEstimate_cast _ (qComp G A β ε c) _ _ _ _ _ w

lemma peelEst_cast (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c, some j⟩)) → Bool) :
    (qPeelEst G A p β ε δ c j w:ℝ) = peelEst G A p β ε δ c j w := by
  unfold qPeelEst peelEst
  rw [← peel_cast]
  exact qEstimate_cast _ _ _ _ _ _ _ w

lemma compEst_cast (c : TComp G A β ε)
    (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool) :
    (qCompEst G A p β ε δ c ws:ℝ) = compEst G A p β ε δ c ws := by
  unfold qCompEst compEst
  rw [component_ok]
  split
  · exact wholeEst_cast _ _ _ _ _ _ _ _
  · rw [Rat.cast_sum]
    apply sum_congr rfl
    intro j _
    rw [Rat.cast_mul,weight_cast,peelEst_cast]

variable {G A p β ε δ}
lemma final_cast (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1-β e) ≤ ((A i).card:ℚ))
    (w : Fin (finalLen G A p β ε δ) → Bool) :
    (qFinal G A p β ε δ w:ℝ) = finalAlg G A p β ε δ w := by
  unfold qFinal finalAlg
  rw [zero_ok hb hs]
  split
  · rw [Rat.cast_mul,remEst_cast,Rat.cast_prod]
    congr 1
    exact prod_congr rfl (fun i _ => compEst_cast _ _ _ _ _ _ _ _)
  · exact Rat.cast_zero

end Bit
#print axioms Bit.final_cast
