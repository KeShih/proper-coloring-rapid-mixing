import Bit.Partition
/-! No irrational edge factors arise during deletion or peeling. -/
open Potts Potts.Counting Potts.Final Finset
namespace Bit
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ)
    (β : Sym2 V → ℚ) (ε : ℚ)

def qRem (e : Sym2 (RP G A β ε)) : ℚ :=
  let e' := e.map Subtype.val
  if e' ∈ dropEdges G A β (etaQ G ε) then 1 else β e'

def qComp (c : TComp G A β ε) (e : Sym2 c) : ℚ :=
  β ((e.map Subtype.val).map Subtype.val)

def qPeel (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card) (e : Sym2 c) : ℚ :=
  if ∃ i, i < j ∧ edgeEnum c.toSimpleGraph i = e then 0 else qComp G A β ε c e

def qWeight (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card) : ℚ :=
  let f := fun i => qComp G A β ε c (edgeEnum c.toSimpleGraph i)
  f j * ∏ i ∈ univ.filter (· < j), (1 - f i)

lemma rem_cast : (fun e => (qRem G A β ε e:ℝ)) =
    remFactor G (betaR β) (etaR G ε) A := by
  funext e
  simp only [qRem,drop_eq,remFactor,modFactor,etaR,betaR,apply_ite Rat.cast,Rat.cast_one]

lemma comp_cast (c : TComp G A β ε) :
    (fun e => (qComp G A β ε c e:ℝ)) = cFactor G A β ε c := rfl

lemma peel_cast (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card) :
    (fun e => (qPeel G A β ε c j e:ℝ)) =
    peelFactor c.toSimpleGraph (cFactor G A β ε c) j := by
  funext e
  unfold qPeel peelFactor
  split <;> simp [qComp,cFactor,compFactor,tightFactor,betaR]

lemma weight_cast (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card) :
    (qWeight G A β ε c j:ℝ) = peelWeight c.toSimpleGraph (cFactor G A β ε c) j := by
  unfold qWeight peelWeight
  dsimp only
  push_cast
  rfl

variable {G A β ε} {K N : ℕ}
def weightWidth (N K : ℕ) := K + N * (K+1)

lemma rem_fits (hb : ∀ e, Fits K (β e)) (e : Sym2 (RP G A β ε)) :
    Fits K (qRem G A β ε e) := by
  unfold qRem
  dsimp only
  split
  · exact Fits.one.mono (Nat.zero_le _)
  · exact hb _

lemma comp_fits (hb : ∀ e, Fits K (β e)) (c : TComp G A β ε) (e : Sym2 c) :
    Fits K (qComp G A β ε c e) := hb _

lemma peel_fits (hb : ∀ e, Fits K (β e)) (c : TComp G A β ε)
    (j : Fin c.toSimpleGraph.edgeFinset.card) (e : Sym2 c) : Fits K (qPeel G A β ε c j e) := by
  unfold qPeel
  split
  · exact Fits.zero.mono (Nat.zero_le _)
  · exact hb _

lemma weight_fits (hb : ∀ e, Fits K (β e)) (hn : G.edgeFinset.card ≤ N)
    (c : TComp G A β ε) (j : Fin c.toSimpleGraph.edgeFinset.card) :
    Fits (weightWidth N K) (qWeight G A β ε c j) := by
  let f := fun i => qComp G A β ε c (edgeEnum c.toSimpleGraph i)
  let s := univ.filter (· < j)
  have h (i) (_ : i ∈ s) : Fits (K+1) (1-f i) := by
    simpa using Fits.one.sub (show Fits K (f i) from hb _)
  have hm : s.card ≤ N := (card_le_univ s).trans (by
    rw [Fintype.card_fin]; exact (cGraph_card_edges_le c).trans hn)
  exact ((show Fits K (f j) from hb _).mul (Fits.prod s _ h)).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _)

end
end Bit
