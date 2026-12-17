import Bit.Arithmetic
import Bit.QFactors
/-! Peeling coefficients. Earlier-edge factors are tabulated once per
coefficient and multiplied as exact rationals. -/
open Finset Potts Potts.Final
namespace Bit.Work
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : V → Finset ℕ) (β : Sym2 V → ℚ) (ε : ℚ)
    (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card)

def weightJob :=
  let γ := fun i => qComp G A β ε c (edgeEnum c.toSimpleGraph i)
  let s := univ.filter (· < j)
  (table (fun i => diff 1 (γ i))).next fun g =>
    ((product s g).next (times (γ j))).pad (2*c.toSimpleGraph.edgeFinset.card+1)

lemma weight_out : (weightJob G A β ε c j).out = qWeight G A β ε c j := by
  simp only [weightJob,out_next,out_pad,product_out,out_table,diff,binaryOp,out_step,times,qWeight]

def weightCost (N K : ℕ) :=
  N*(fee (0+K+1)+1) +
    (reduceCost N (K+1) + fee (K+N*(K+1)+1) + (2*N+1))

lemma weight_ticks {K N : ℕ} (hb : ∀ e, Fits K (β e)) (hm : G.edgeFinset.card ≤ N) :
    (weightJob G A β ε c j).ticks ≤ weightCost N K := by
  have he := (cGraph_card_edges_le c).trans hm
  let f := fun i => qComp G A β ε c (edgeEnum c.toSimpleGraph i)
  let g := fun i => 1 - f i
  let s := univ.filter (· < j)
  have h (i) : Fits K (f i) := hb _
  have hs : s.card ≤ N := (card_le_univ _).trans (by simpa)
  have hg (i) (_ : i ∈ s) : Fits (K+1) (g i) := by simpa [g] using Fits.one.sub (h i)
  apply next_bound
  · exact table_bound (by simpa) (fun i => binaryOp_ticks (A := 0) _ Fits.one (h i))
  simp only [out_table,diff,binaryOp,out_step]
  apply Nat.add_le_add _ (Nat.succ_le_succ (Nat.mul_le_mul_left 2 he))
  apply next_bound (product_ticks hs hg)
  rw [product_out]
  exact binaryOp_ticks (· * ·) (h j)
    ((Fits.prod _ _ hg).mono (Nat.mul_le_mul_right _ hs))

end
end Bit.Work
