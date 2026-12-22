import Bit.BranchWidth
import Bit.Monotone
import Bit.RationalClaim
/-! Rational implementation of the exception reduction, with a bound
polynomial in the original input and the branch count. -/
open Finset Potts Potts.Final Thermal.Exceptions
namespace Bit
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (L : V → Finset ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

def conditioned (i : Branch S L) : Program :=
  listProgram (splitGraph G S) (splitList S L i.val) (splitFactor β) ε (splitError S L δ)

def sumProgram {ι : Type} [Fintype ι] (P : ι → Program) : Program :=
  let len := fun i => (P i).length
  ⟨∑ i, len i,fun w => ∑ i, (P i).eval (splitTape len w i)⟩

def exceptionalProgram := sumProgram (conditioned G (exceptional G L β) L β ε δ)

def branchTest : Bool :=
  decide (∃ i : Branch S L,
    decideLists (zeroGraph (splitGraph G S) (splitFactor β)) (splitList S L i.val) = true)

def exceptionLength (N E D r : ℕ) := r * tapeBound (branchN N) E (r+1+D)

def exceptionWidth (N E K r : ℕ) :=
  r * (resultWidth (branchN N) E (branchK K r) + branchN N * branchK K r + 1)

variable {G S L β ε δ}

lemma sum_program_accuracy {ι : Type} [Fintype ι] (P : ι → Program) (z : ι → ℝ)
    {t : ℚ} (hd : 0 ≤ δ) (he : (t:ℝ) = (δ:ℝ)/((Fintype.card ι:ℝ) + 1))
    (h : ∀ i, Estimate (P i).real.bits (P i).real.run (z i) ε t) :
    Estimate (sumProgram P).real.bits (sumProgram P).real.run (∑ i, z i) ε δ := by
  let len := fun i => (P i).length
  let f := fun i => (P i).real.run
  have hf : (sumProgram P).real.run = total len f := by
    funext w
    exact Rat.cast_sum _ _
  rw [hf]
  exact add_estimates len f z (by exact_mod_cast hd) (fun i => by rw [← he]; exact h i)

theorem exceptional_rational (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1) :
    let S := exceptional G L β
    let r := ∏ i ∈ S, (L i).card
    let P := exceptionalProgram G L β ε δ
    (branchTest G S L β = true ↔ 0 < trueZ G β L) ∧
    Estimate P.real.bits P.real.run (trueZ G β L) ε δ ∧
    P.length ≤ exceptionLength (listSize G L) (invUp ε) (Nat.clog 2 (invUp δ)) r ∧
    ∀ w, Fits (exceptionWidth (listSize G L) (invUp ε) (dataWidth G β ε δ) r) (P.eval w) := by
  let S := exceptional G L β
  let r := Fintype.card (Branch S L)
  let P := conditioned G S L β ε δ
  let z := fun i : Branch S L => trueZ (splitGraph G S) (splitFactor β) (splitList S L i.val)
  have hz : ∑ i, z i = trueZ G β L := sum_Z G S L β
  have hs (i : V) (hi : i ∉ S) :
      ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ((L i).card:ℚ) :=
    le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hf := split_factor_ok G S β hb
  have hsp (i : Branch S L) := spare_ok G S L β hb hs i.val
  obtain ⟨ht,ht1⟩ := splitError_ok S L hd hd1
  have hall (i : Branch S L) := list_rational hf (hsp i) he he1 ht ht1
  have h0 (i : Branch S L) : 0 ≤ z i := (hall i).2.1.1
  dsimp only
  rw [← count_branches,← hz]
  refine ⟨?_,?_,?_,?_⟩
  · rw [branchTest,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi⟩
      exact lt_of_lt_of_le ((hall i).1.mp hi) (single_le_sum (fun j _ => h0 j) (mem_univ i))
    · intro h
      by_contra hn
      exact h.not_ge (sum_nonpos fun i _ => le_of_not_gt fun hp => hn ⟨i,(hall i).1.mpr hp⟩)
  · exact sum_program_accuracy P z (t := splitError S L δ) hd.le
      (by unfold splitError; push_cast; rfl) (fun i => (hall i).2.1)
  · let b := tapeBound (branchN (listSize G L)) (invUp ε) (r+1+Nat.clog 2 (invUp δ))
    have h (i : Branch S L) : (P i).length ≤ b :=
      (hall i).2.2.1.trans (tape_mono (copy_size G S L i) le_rfl (risk_mono r))
    change ∑ i, (P i).length ≤ r * b
    apply (sum_le_sum (fun i _ => h i)).trans
    rw [sum_const,card_univ,smul_eq_mul]
  · intro w
    let N := branchN (listSize G L)
    let K := branchK (dataWidth G β ε δ) r
    have h (i : Branch S L) (w' : Wire.Bits (P i).length) :
        Fits (resultWidth N (invUp ε) K + N*K) ((P i).eval w') := by
      have hn := copy_size G S L i
      have hk := copy_width G S L β ε δ
      exact ((hall i).2.2.2 w').mono
        (Nat.add_le_add (result_mono hn le_rfl hk) (Nat.mul_le_mul hn hk))
    let len := fun i => (P i).length
    let t := splitTape len w
    exact (Fits.sum univ (fun i => (P i).eval (t i)) (fun i _ => h i _)).mono
      (by rw [card_univ]; exact le_rfl)

end
end Bit
#print axioms Bit.exceptional_rational
