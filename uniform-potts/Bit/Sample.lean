import Bit.Trials
import Bit.Dyadic
import Bit.Bounds

/-! A rational implementation of a complete estimator for a residual instance.
Array positions are supplied by the caller. -/
open Finset Potts Potts.Sampling
namespace Bit
open Decision Wire
variable {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (γ : Sym2 W → ℚ)
    (L : W → Finset ℕ) (p : ℕ) (l e d : ℚ)

section
variable (r D t : ℕ) (ord : W ≃ Fin (Fintype.card W))
    (edges : Sym2 W ≃ Fin (Fintype.card (Sym2 W)))

def hit (k : Fin (Fintype.card W)) (w : Bits (t * bitsPerStep W r D)) : Bool :=
  let block := fun v => if (ord v).val < k.val then ∅ else L v
  let act := fun v => if (ord v).val < k.val then 1 else l
  let start := fun v => p + (ord v).val
  let step := fun x ω => localStep H γ act block p r D x ω ord
  let X := run step start t (tickets r D t (decode edges ord r D) w)
  decide (X (ord.symm k) = start (ord.symm k))

theorem hit_iff (k : Fin (Fintype.card W)) (w : Bits (t * bitsPerStep W r D)) :
    hit H γ L p l r D t (Fintype.equivFin W) (Fintype.equivFin (Sym2 W)) k w = true ↔
    blankAt p (Fintype.equivFin W).symm k
      (Wire.explicit H (fun e => γ e) L p (Fintype.equivFin W).symm l r D t k w) := by
  simp only [hit,decide_eq_true_eq,step_eq,Wire.explicit,Wire.chain,blankAt]
  have ha : (fun v => ((if ((Fintype.equivFin W) v).val < k.val then 1 else l : ℚ) : ℝ)) =
      pinLam (fun _ => (l:ℝ)) (Fintype.equivFin W).symm k.val := by
    funext v
    simp only [pinLam,Equiv.symm_symm,apply_ite Rat.cast,Rat.cast_one]
  rw [ha]
  rfl
end

noncomputable def value (ord : W ≃ Fin (Fintype.card W))
    (edges : Sym2 W ≃ Fin (Fintype.card (Sym2 W))) (w : Bits (estLen W H p l e d)) : ℚ :=
  let n := Fintype.card W
  let r := labelBits p n
  let D := places n H.edgeFinset.card p l e
  let t := draws n p l e
  batches n (trials n p l e) (t * bitsPerStep W r D) (rounds d) l
    (hit H γ L p l r D t ord edges) w

noncomputable def qEstimate := value H γ L p l e d (Fintype.equivFin W)
  (Fintype.equivFin (Sym2 W))

lemma qEstimate_cast (w : Bits (estLen W H p l e d)) :
    (qEstimate H γ L p l e d w : ℝ) =
    estimate H (fun e => γ e) L p l e d w := by
  unfold qEstimate value estimate pottsEstimate
  apply batches_cast
  exact hit_iff H γ L p l _ _ _

variable {N E D K : ℕ}
lemma qEstimate_fits (h : Limits (Fintype.card W) H.edgeFinset.card p N E D l e d)
    (hl : Fits K l) (w : Bits (estLen W H p l e d)) :
    Fits (batchWidth N (sampleBound N E) K) (qEstimate H γ L p l e d w) := by
  unfold qEstimate value
  dsimp only
  refine (batches_bound hl _ _).mono ?_
  have := h.hn
  have := h.sample
  unfold batchWidth
  gcongr

end Bit
#print axioms Bit.qEstimate_cast
