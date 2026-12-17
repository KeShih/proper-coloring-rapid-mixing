import Potts.Sampling.EstimateChain

/-! Decoding words by left shifts. Each field is obtained from a disjoint
slice of the tape. No table indexed by an entire random ticket is needed. -/
open Potts Potts.Sampling
namespace Bit.Wire
abbrev Bits (n : ℕ) := Fin n → Bool

def halves (m n : ℕ) : Bits (m+n) ≃ Bits m × Bits n :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def coin : Bits 1 ≃ Bool := Equiv.funUnique _ _

def word : (n : ℕ) → Bits n ≃ Fin (2^n)
  | 0 => Equiv.ofUnique _ (Fin 1)
  | n+1 => (halves n 1).trans
    ((Equiv.prodCongr (word n) (coin.trans finTwoEquiv.symm)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)))

def join {m n : ℕ} {A B : Type*} (a : Bits m ≃ A) (b : Bits n ≃ B) :
    Bits (m+n) ≃ A × B :=
  (halves m n).trans (Equiv.prodCongr a b)

def repeatField {I : Type*} [Fintype I] {A : Type*} {n : ℕ}
    (ord : I ≃ Fin (Fintype.card I)) (a : Bits n ≃ A) :
    Bits (Fintype.card I * n) ≃ (I → A) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans (Equiv.arrowCongr ord.symm a)

variable {V : Type*} [Fintype V] [DecidableEq V]

def decode (e : Sym2 V ≃ Fin (Fintype.card (Sym2 V))) (v : V ≃ Fin (Fintype.card V))
    (r D : ℕ) : Bits (bitsPerStep V r D) ≃ Ticket V r D :=
  let h : Fintype.card (Sym2 V)*D + (Fintype.card V*D +
        (1 + (r + (r + (D + Fintype.card V))))) = bitsPerStep V r D := by
    unfold bitsPerStep
    omega
  (Equiv.arrowCongr (finCongr h.symm) (Equiv.refl Bool)).trans
    (join (repeatField e (word D)) (join (repeatField v (word D))
      (join coin (join (word r) (join (word r) (join (word D)
        (Equiv.arrowCongr v.symm (Equiv.refl Bool))))))))

def tickets (r D t : ℕ) (decoder : Bits (bitsPerStep V r D) ≃ Ticket V r D) :
    Bits (t * bitsPerStep V r D) ≃ (Fin t → Ticket V r D) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.curry _ _ _)).trans (Equiv.arrowCongr (Equiv.refl _) decoder)

noncomputable section
variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ)
    (lam : V → ℝ) (A : V → Finset ℕ) (p r D t : ℕ)

def chain (d : Bits (bitsPerStep V r D) ≃ Ticket V r D)
    (w : Bits (t * bitsPerStep V r D)) :=
  run (tstep G β lam A p r D) (blank p) t (tickets r D t d w)

lemma law (d : Bits (bitsPerStep V r D) ≃ Ticket V r D) (E : (V → ℕ) → Prop) :
    blockProb (chain G β lam A p r D t d) E = blockProb (sampler G β lam A p r D t) E := by
  let P := fun (w : Fin t → Ticket V r D) => E (run (tstep G β lam A p r D) (blank p) t w)
  exact (tapeProb_equiv (tickets r D t d) P).trans
    (tapeProb_equiv (tickets r D t (ticketEquiv V r D)) P).symm

def explicit (ord : Fin (Fintype.card V) ≃ V) (l : ℝ) (r D t : ℕ) (k : Fin (Fintype.card V)) :=
  chain G β (pinLam (fun _ => l) ord k) (pinList A ord k) p r D t
    (decode (Fintype.equivFin (Sym2 V)) ord.symm r D)

lemma residual {ord : Fin (Fintype.card V) ≃ V} {l ψ : ℝ}
    (h : ResidualSampler G β (fun _ => l) A p ord (chainSampler G β A p ord l r D t) ψ) :
    ResidualSampler G β (fun _ => l) A p ord (explicit G β A p ord l r D t) ψ := by
  intro k E
  unfold explicit
  rw [law]
  exact h k E

end
end Bit.Wire
#print axioms Bit.Wire.residual
