import Bit.Rational

/-! Uniform binary bounds on the arithmetic at every layer. -/
open Finset Potts Potts.Counting Potts.Final
namespace Bit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ} {β : Sym2 V → ℚ} {ε δ : ℚ} {N E D K : ℕ}

def estimateWidth (N E K : ℕ) := batchWidth N (sampleBound N E) (parameterWidth N K)
def compWidth (N E K : ℕ) :=
  estimateWidth N E K + N * (weightWidth N K + estimateWidth N E K + 1)
def resultWidth (N E K : ℕ) := estimateWidth N E K + N * compWidth N E K

theorem remEst_fits (h : Control G p ε δ N E D) (he : Fits K ε)
    (w : Fin (subLen G A p β ε δ none) → Bool) :
    Fits (estimateWidth N E K) (qRemEst G A p β ε δ w) :=
  qEstimate_fits _ _ _ _ _ _ _ h.rem (width_rem h he) w

theorem wholeEst_fits (h : Control G p ε δ N E D) (he : Fits K ε) (c : TComp G A β ε)
    (w : Fin (subLen G A p β ε δ (some ⟨c,none⟩)) → Bool) :
    Fits (estimateWidth N E K) (qWholeEst G A p β ε δ c w) :=
  qEstimate_fits _ _ _ _ _ _ _ (h.whole c) (width_comp h he c) w

theorem peelEst_fits (h : Control G p ε δ N E D) (he : Fits K ε) (c : TComp G A β ε)
    (j : Fin c.toSimpleGraph.edgeFinset.card)
    (w : Fin (subLen G A p β ε δ (some ⟨c,some j⟩)) → Bool) :
    Fits (estimateWidth N E K) (qPeelEst G A p β ε δ c j w) :=
  qEstimate_fits _ _ _ _ _ _ _ (h.peel c j) (width_comp h he c) w

theorem compEst_fits (h : Control G p ε δ N E D) (he : Fits K ε) (hb : ∀ e, Fits K (β e))
    (c : TComp G A β ε) (ws : (j : Option (Fin c.toSimpleGraph.edgeFinset.card)) →
      Fin (subLen G A p β ε δ (some ⟨c, j⟩)) → Bool) :
    Fits (compWidth N E K) (qCompEst G A p β ε δ c ws) := by
  unfold qCompEst
  split
  · exact (wholeEst_fits h he c _).mono (Nat.le_add_right ..)
  · have hn : G.edgeFinset.card ≤ N := by have := h.size; omega
    refine (Fits.sum _ _ (fun j _ => (weight_fits hb hn c j).mul
      (peelEst_fits h he c j (ws (some j))))).mono ?_
    rw [card_univ,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ ((cGraph_card_edges_le c).trans hn)).trans (Nat.le_add_left ..)

theorem final_fits (h : Control G p ε δ N E D) (he : Fits K ε) (hb : ∀ e, Fits K (β e))
    (w : Fin (finalLen G A p β ε δ) → Bool) :
    Fits (resultWidth N E K) (qFinal G A p β ε δ w) := by
  unfold qFinal
  split
  · refine ((remEst_fits h he _).mul
      (Fits.prod _ _ (fun c _ => compEst_fits h he hb c _))).mono ?_
    rw [card_univ]
    have hh : Fintype.card V ≤ N := by have := h.size; omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_TComp_le.trans hh)) _
  · exact Fits.zero.mono (Nat.zero_le _)

end Bit
#print axioms Bit.final_fits
