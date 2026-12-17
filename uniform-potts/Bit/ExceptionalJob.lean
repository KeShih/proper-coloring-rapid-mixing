import Bit.CopyMass
import Bit.Family
/-! Conditioning costs, including exceptional-set detection and the
empty-branch case. The left-to-right assignment table first checks
for empty lists. The number of live prefixes is bounded by
`costed_prefix` when every list is nonempty. -/
open Finset Potts Potts.Final Thermal.Exceptions
namespace Bit.Work
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (L : V → Finset ℕ)
    (β : Sym2 V → ℚ) (ε δ : ℚ)

def exceptionalJob :=
  select univ fun v =>
    let edges := G.incidenceFinset v
    let f := fun e => diff 1 (β e)
    let a := (total edges fun e => (f e).out).next (fun x => less (L v).card x)
    a.pad ((∑ e ∈ edges, (f e).ticks) + G.edgeFinset.card + 2)

lemma exceptional_out : (exceptionalJob G L β).out = exceptional G L β := by
  simp only [exceptionalJob,out_select,out_pad,out_next,diff,binaryOp,out_step,total_out,
    less,decide_eq_true_eq,exceptional]

def exceptionCost (M : ℕ) :=
  M*(reduceCost M (M+1) + fee (M+M*((M+1)+1)+1) + (M*fee (0+M+1)+M+2)+1)

def branchMachine (i : Branch S L) :=
  listMachine (splitGraph G S) (splitList S L i.val) (splitFactor β) ε (splitError S L δ)

def sumMachine {ι : Type} [Fintype ι] (M : ι → Machine) : Machine :=
  let len := fun i => (M i).bits
  ⟨∑ i, len i, fun w => (table (fun i => (M i).run (splitTape len w i))).next (total univ)⟩

def enumCost (n m r : ℕ) := 32*(n+m+1)^3*(r+1)

def exceptMachine : Machine :=
  let S := exceptional G L β
  let M := sumMachine (branchMachine G S L β ε δ)
  let t := (exceptionalJob G L β).ticks + enumCost (Fintype.card V) G.edgeFinset.card
    (Fintype.card (Branch S L))
  ⟨M.bits,fun w => (M.run w).pad t⟩

lemma sum_erases {ι : Type} [Fintype ι] (M : ι → Machine) :
    (sumMachine M).erase = sumProgram (fun i => (M i).erase) := by
  unfold Machine.erase sumMachine sumProgram
  dsimp only
  congr 1
  funext w
  exact total_out _ _

lemma except_erases : (exceptMachine G L β ε δ).erase = exceptionalProgram G L β ε δ := by
  let S := exceptional G L β
  change (sumMachine (branchMachine G S L β ε δ)).erase =
    sumProgram (conditioned G S L β ε δ)
  rw [sum_erases]
  congr 1
  funext i
  exact list_erases _ _ _ _ _

variable {G S L β ε δ} {M R : ℕ}

lemma exceptional_ticks (h : listMass G L β ε δ ≤ M) :
    (exceptionalJob G L β).ticks ≤ exceptionCost M := by
  unfold listMass listSize dataWidth at h
  have hn : Fintype.card V ≤ M := by omega
  have hm : G.edgeFinset.card ≤ M := by omega
  apply select_bound (card_univ.le.trans hn)
  intro v _
  have hs := (card_le_card (G.incidenceFinset_subset v)).trans hm
  have hl : (L v).card ≤ M :=
    (single_le_sum (f := fun i => (L i).card) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
      (by omega)
  have hb (e) (he : e ∈ G.incidenceFinset v) : Fits M (β e) :=
    (Fits.input _).mono ((single_le_sum (f := fun e => height (β e)) (fun _ _ => Nat.zero_le _)
      (G.incidenceFinset_subset v he)).trans (by omega))
  have hf (e) (he : e ∈ G.incidenceFinset v) : Fits (M+1) (1-β e) := by
    simpa using Fits.one.sub (hb e he)
  apply Nat.add_le_add
  · apply next_bound
    · exact total_ticks hs hf
    · rw [total_out]
      exact binaryOp_ticks _ ((Fits.nat _).mono hl)
        ((Fits.sum _ _ hf).mono (Nat.mul_le_mul_right _ hs))
  · exact Nat.add_le_add_right
      (Nat.add_le_add (sum_bound hs (fun e he => binaryOp_ticks _ Fits.one (hb e he))) hm) _

def oneWidth (m : ℕ) := resultWidth m m m + m*m

lemma list_padded (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1-β e) ≤ ((L i).card:ℚ))
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (h : listMass G L β ε δ ≤ M) :
    let P := listMachine G L β ε δ
    P.bits ≤ tapeBound M M M ∧ ∀ w, Fits (oneWidth M) (P.run w).out := by
  have he' := (list_rational hb hs he he1 hd hd1).2
  rw [← list_erases] at he'
  unfold listMass at h
  have hn : listSize G L ≤ M := by omega
  have hk : dataWidth G β ε δ ≤ M := by omega
  have ha : invUp ε ≤ M := by omega
  have ht : Nat.clog 2 (invUp δ) ≤ M := by omega
  exact ⟨he'.2.1.trans (tape_mono hn ha ht),fun w =>
    (he'.2.2 w).mono (Nat.add_le_add (result_mono hn ha hk) (Nat.mul_le_mul hn hk))⟩

def branchTime (m r : ℕ) :=
  (r*(listCost (copyMass m r)+1)+reduceCost r (oneWidth (copyMass m r))) +
    (exceptionCost m + enumCost m m r)

lemma except_ticks (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (h : listMass G L β ε δ ≤ M) (hr : Fintype.card (Branch (exceptional G L β) L) ≤ R)
    (w : Wire.Bits (exceptMachine G L β ε δ).bits) :
    ((exceptMachine G L β ε δ).run w).ticks ≤ branchTime M R := by
  let S := exceptional G L β
  have hs (i : V) (hi : i ∉ S) : ∑ e ∈ G.incidenceFinset i, (1-β e) ≤ ((L i).card:ℚ) :=
    le_of_not_gt (fun hz => hi (mem_filter.mpr ⟨mem_univ _,hz⟩))
  have hf := split_factor_ok G S β hb
  have hsp (i : Branch S L) := spare_ok G S L β hb hs i.val
  obtain ⟨ht,ht1⟩ := splitError_ok S L hd hd1
  have hm (i : Branch S L) := copy_mass G S L β ε δ h hr i
  let a := branchMachine G S L β ε δ
  let len := fun i => (a i).bits
  let tape := splitTape len w
  have hp (i : Branch S L) : ((a i).run (tape i)).ticks ≤ listCost (copyMass M R) :=
    list_ticks hf (hsp i) he he1 ht ht1 (hm i) _
  have hw (i : Branch S L) (_ : i ∈ univ) :
      Fits (oneWidth (copyMass M R)) ((a i).run (tape i)).out :=
    (list_padded hf (hsp i) he he1 ht ht1 (hm i)).2 _
  have hec := exceptional_ticks h
  have hn : Fintype.card V ≤ M := by unfold listMass listSize at h; omega
  have hg : G.edgeFinset.card ≤ M := by unfold listMass listSize at h; omega
  have hu : enumCost (Fintype.card V) G.edgeFinset.card (Fintype.card (Branch S L)) ≤
      enumCost M M R := by
    unfold enumCost
    gcongr
  exact Nat.add_le_add
    (next_bound (table_bound hr hp) (total_ticks (card_univ.le.trans hr) hw))
    (Nat.add_le_add hec hu)

end
end Bit.Work
