import Bit.SweepJob
import Bit.Arithmetic
/-! Charges for dyadic flags and one transition. For denominator 2^D
one may evaluate the threshold by D left shifts and a comparison.
The denominator for the random size cap has at most D+1 bits. -/
open Finset Potts Potts.Sampling
namespace Bit.Work
open Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℚ) (l : V → ℚ)
  (A : V → Finset ℕ) (p r D : ℕ) (v : V ≃ Fin (Fintype.card V))
  (x : V → ℕ) (w : Ticket V r D)

def tossCost (D K : ℕ) := (D+16)*fee (K+D+3)

def toss (D : ℕ) (u : Fin (2^D)) (q : ℚ) :=
  step (keep D u q) (tossCost D (height q))

def flagsJob :=
  (select univ (fun e => toss D (w.1 e)
    (if e ∈ G.edgeFinset ∧ e ∉ mono G x then 1 - β e else 0))).next fun E =>
  (select univ (fun i => toss D (w.2.1 i)
    (if x i = p + (v i).val then 1 else l i))).write fun T => (E,T)

def prepCost (n D : ℕ) := 8*n + (D+4)*fee (D+1) + 3

def localJob : Job (V → ℕ) :=
  if w.2.2.1 then step x 1
  else
    (flagsJob G β l p r D v x w).next fun F =>
      let B := fun i => if i ∈ F.2 then insert (p + (v i).val) (A i) else A i
      (sweepJob (hard F.1) B x w.2.2.2.1 w.2.2.2.2.1
        (min (Fintype.card V + 1) (2^D / (w.2.2.2.2.2.1.val + 1)))
          w.2.2.2.2.2.2).pad (prepCost (Fintype.card V) D)

lemma flags_out : (flagsJob G β l p r D v x w).out = flags G β l p r D x w v := by
  simp only [flagsJob,out_next,out_select,toss,out_step,out_write,Decision.flags]
  rfl

lemma local_out : (localJob G β l A p r D v x w).out = localStep G β l A p r D x w v := by
  unfold localJob localStep
  split
  · rfl
  · simp only [out_next,flags_out,out_pad,sweep_out]

def flagCost (N M K : ℕ) := (N*N)*(tossCost M (K+1) + 1) + (N*(tossCost M K + 1)+1)
def moveCost (N M K : ℕ) := flagCost N M K + (sweepCost N + prepCost N M) + 1

variable {N M K : ℕ}

lemma toss_ticks {D : ℕ} (u : Fin (2^D)) {q : ℚ} (h : Fits K q) (hd : D ≤ M) :
    (toss D u q).ticks ≤ tossCost M K :=
  Nat.mul_le_mul (Nat.add_le_add_right hd _) (fee_mono
    (Nat.add_le_add_right (Nat.add_le_add (height_bound h) hd) _))

lemma flags_ticks (hn : Fintype.card V ≤ N) (hd : D ≤ M)
    (hb : ∀ e, Fits K (β e)) (hl : ∀ i, Fits K (l i)) :
    (flagsJob G β l p r D v x w).ticks ≤ flagCost N M K := by
  apply next_bound
  · apply select_bound (card_univ.le.trans (sym_size _ hn))
    intro e _
    refine toss_ticks _ ?_ hd
    split
    · simpa using Fits.one.sub (hb e)
    · exact Fits.zero.mono (Nat.zero_le _)
  · apply Nat.add_le_add_right
    apply select_bound (card_univ.le.trans hn)
    intro i _
    refine toss_ticks _ ?_ hd
    split
    · exact Fits.one.mono (Nat.zero_le _)
    · exact hl i

lemma local_ticks (hn : Fintype.card V ≤ N) (hd : D ≤ M)
    (hb : ∀ e, Fits K (β e)) (hl : ∀ i, Fits K (l i)) :
    (localJob G β l A p r D v x w).ticks ≤ moveCost N M K := by
  unfold localJob moveCost
  split
  · exact Nat.le_add_left _ _
  apply le_trans _ (Nat.le_succ _)
  apply next_bound (flags_ticks _ _ _ _ _ _ _ _ _ hn hd hb hl)
  apply Nat.add_le_add (sweep_ticks _ _ _ _ _ _ _ hn)
  have hf := fee_mono (Nat.succ_le_succ hd)
  unfold prepCost
  gcongr

end Bit.Work
