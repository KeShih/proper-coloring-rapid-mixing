import Bit.Flip
/-! Exact rational comparisons for one step of the rounded chain. -/
open Finset Potts Potts.Sampling
namespace Bit.Decision
variable {V : Type*} [Fintype V] [DecidableEq V]

def keep (D : ℕ) (u : Fin (2^D)) (q : ℚ) : Bool :=
  decide (((u.val + 1 : ℕ) : ℚ) ≤ q * 2^D)

lemma keep_iff (D : ℕ) (u : Fin (2^D)) (q : ℚ) :
    keep D u q = true ↔ u.val < ⌊(q:ℝ) * 2^D⌋₊ := by
  simp only [keep,decide_eq_true_eq]
  have h : (((u.val + 1 : ℕ) : ℚ) ≤ q * 2^D) ↔
      (((u.val + 1 : ℕ) : ℝ) ≤ (q:ℝ) * 2^D) := by exact_mod_cast Iff.rfl
  rw [h,Nat.lt_iff_add_one_le]
  by_cases hq : 0 ≤ (q:ℝ) * 2^D
  · exact (Nat.le_floor_iff hq).symm
  · have hh := lt_of_not_ge hq
    rw [Nat.floor_of_nonpos hh.le]
    exact iff_of_false (not_le.mpr (hh.trans_le (Nat.cast_nonneg _))) (by omega)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℚ) (l : V → ℚ)
    (A : V → Finset ℕ) (p r D : ℕ) (x : V → ℕ) (w : Ticket V r D)

def flags (v : V ≃ Fin (Fintype.card V)) : Finset (Sym2 V) × Finset V :=
  (univ.filter (fun e => keep D (w.1 e)
    (if e ∈ G.edgeFinset ∧ e ∉ mono G x then 1 - β e else 0)),
   univ.filter (fun i => keep D (w.2.1 i)
    (if x i = p + (v i).val then 1 else l i)))

lemma flags_eq :
    flags G β l p r D x w (Fintype.equivFin V) =
      ticketFlags G (fun e => β e) (fun i => l i) p r D x w := by
  unfold flags ticketFlags
  apply Prod.ext
  · ext e
    simp only [mem_filter,keep_iff,edgeProb,apply_ite Rat.cast,Rat.cast_sub,Rat.cast_one,
      Rat.cast_zero]
  · apply Finset.ext
    intro i
    rw [mem_filter,mem_filter]
    simp only [keep_iff,siteProb,mem_univ,true_and,apply_ite Rat.cast,Rat.cast_one]
    have hm : i ∈ blanks p x ↔ x i = p + ((Fintype.equivFin V) i).val := by
      unfold blanks
      rw [mem_filter,and_iff_right (mem_univ i)]
      rfl
    by_cases h : i ∈ blanks p x
    · rw [if_pos (hm.mp h),if_pos h]
    · rw [if_neg (mt hm.mpr h),if_neg h]

def localStep (v : V ≃ Fin (Fintype.card V)) : V → ℕ :=
  if w.2.2.1 then x
  else
    let F := flags G β l p r D x w v
    let B := fun i => if i ∈ F.2 then insert (p + (v i).val) (A i) else A i
    sweep (hard F.1) B x w.2.2.2.1 w.2.2.2.2.1
      (min (Fintype.card V + 1) (2^D / (w.2.2.2.2.2.1.val + 1))) w.2.2.2.2.2.2

lemma step_eq : localStep G β l A p r D x w (Fintype.equivFin V) =
    tstep G (fun e => β e) (fun v => l v) A p r D x w := by
  simp only [localStep,flags_eq,sweep_eq,tstep,move,thrOf]
  rfl

end Bit.Decision
#print axioms Bit.Decision.step_eq
