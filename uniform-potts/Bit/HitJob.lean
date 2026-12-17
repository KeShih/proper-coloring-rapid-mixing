import Bit.StepJob
import Bit.Sample

/-! One independently initialized residual sample. A field of b bits
is decoded by b shifts and additions. Its layout uses only address
arithmetic on row indices and block offsets. -/
open Potts Potts.Sampling
namespace Bit.Work
open Wire Decision

lemma passes_out {α T : Type*} (f : α → T → Job α) (x : α) (t : ℕ) (tape : Fin t → T) :
    (passes f x t tape).out = run (fun y v => (f y v).out) x t tape := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih => rw [passes,run,out_next,ih]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (β : Sym2 V → ℚ) (L : V → Finset ℕ) (p : ℕ) (l : ℚ)
  (r D t : ℕ) (v : V ≃ Fin (Fintype.card V))
  (edges : Sym2 V ≃ Fin (Fintype.card (Sym2 V)))

def hitJob (k : Fin (Fintype.card V)) (w : Bits (t * bitsPerStep V r D)) :=
  let block := fun i => if (v i).val < k.val then ∅ else L i
  let act := fun i => if (v i).val < k.val then 1 else l
  let start := fun i => p + (v i).val
  let input := step (tickets r D t (decode edges v r D) w)
    (16 * (Fintype.card V + t * bitsPerStep V r D + 1))
  input.next fun tape =>
    ((passes (localJob G β act block p r D v) start t tape).write
      (fun x => decide (x (v.symm k) = start (v.symm k)))).pad 5

lemma hit_out (k : Fin (Fintype.card V)) (w : Bits (t * bitsPerStep V r D)) :
    (hitJob G β L p l r D t v edges k w).out = hit G β L p l r D t v edges k w := by
  simp only [hitJob,out_next,out_step,out_pad,out_write,passes_out,local_out,hit]

def hitCost (N M T B K : ℕ) := 16 * (N+T*B+1) + (T*moveCost N M K+1+5)

variable {N M T B K : ℕ}

lemma hit_ticks (hn : Fintype.card V ≤ N) (hd : D ≤ M) (ht : t ≤ T)
    (he : bitsPerStep V r D ≤ B) (hb : ∀ e, Fits K (β e)) (hl : Fits K l)
    (k : Fin (Fintype.card V)) (w : Bits (t * bitsPerStep V r D)) :
    (hitJob G β L p l r D t v edges k w).ticks ≤ hitCost N M T B K := by
  apply next_bound
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add hn (Nat.mul_le_mul ht he)) _)
  · apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply le_trans _ (Nat.mul_le_mul_right _ ht)
    apply passes_bound
    intro x ω
    apply local_ticks _ _ _ _ _ _ _ _ x ω hn hd hb
    intro i
    split
    · exact Fits.one.mono (Nat.zero_le _)
    · exact hl

end Bit.Work
