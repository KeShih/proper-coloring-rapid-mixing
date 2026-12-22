import Bit.BatchTable
import Bit.HitJob
import Bit.Params
/-! Full cost for an estimated factor, including the tape layout and
the integer schedule. Binary ceilings use integer division. A base-two
ceiling log takes at most the displayed number of doubling steps. -/
open Finset Potts Potts.Final Potts.Sampling
namespace Bit.Work
open Wire
noncomputable section

def planCost (r D s : ℕ) := 256+16*(r+D+s+1)

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
  [DecidableRel H.Adj] (γ : Sym2 V → ℚ) (L : V → Finset ℕ) (p : ℕ) (l e d : ℚ)

def factorJob (w : Bits (estLen V H p l e d)) :=
  let n := Fintype.card V
  let r := labelBits p n
  let b := places n H.edgeFinset.card p l e
  let t := draws n p l e
  let f := hitJob H γ L p l r b t (Fintype.equivFin V) (Fintype.equivFin (Sym2 V))
  (survey l f (trials n p l e) (rounds d) w).pad (planCost r b (rounds d))

lemma factor_out (w : Bits (estLen V H p l e d)) :
    (factorJob H γ L p l e d w).out = qEstimate H γ L p l e d w := by
  let n := Fintype.card V
  let r := labelBits p n
  let b := places n H.edgeFinset.card p l e
  let t := draws n p l e
  let f := hitJob H γ L p l r b t (Fintype.equivFin V) (Fintype.equivFin (Sym2 V))
  refine (survey_out (m := trials n p l e) (s := rounds d) l f w).trans ?_
  have hh : (fun i u => (f i u).out) =
      hit H γ L p l r b t (Fintype.equivFin V) (Fintype.equivFin (Sym2 V)) :=
    funext fun i => funext fun u => hit_out _ _ _ _ _ _ _ _ _ _ i u
  rw [hh]
  rfl

def factorCost (N E D K : ℕ) :=
  surveyCost N (sampleBound N E) (2*batchBound N D+1) K
      (hitCost N (precisionBound N E) (stepBound N E) (ticketBound N E) K) +
    planCost (pairBound N) (precisionBound N E) (batchBound N D)

variable {N E D K : ℕ}

lemma factor_ticks (h : Limits (Fintype.card V) H.edgeFinset.card p N E D l e d)
    (hl : Fits K l) (hg : ∀ f, Fits K (γ f)) (w : Bits (estLen V H p l e d)) :
    (factorJob H γ L p l e d w).ticks ≤ factorCost N E D K := by
  apply Nat.add_le_add
  · apply survey_ticks _ _ h.hn h.sample (Nat.succ_le_succ (Nat.mul_le_mul_left _ h.hd)) hl
    exact hit_ticks _ _ _ _ _ _ _ _ _ _ h.hn h.prec h.step (h.ticket V) hg hl
  · have := h.labels
    have := h.prec
    have := h.hd
    unfold planCost
    omega
end
end Bit.Work
