import Bit.Meter
/-! Size control while copying exceptional vertices. An input name is
repeated at most once per port. -/
open Finset Potts Potts.Final Thermal.Exceptions
namespace Bit.Work
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (L : V → Finset ℕ) (β : Sym2 V → ℚ) (ε δ : ℚ)

lemma copy_public (i : Branch S L) :
    publicWidth (splitList S L i.val) ≤ Fintype.card V * (Fintype.card V + 1) * publicWidth L := by
  unfold publicWidth
  have hn : (univ : Finset (Copy V)).card ≤ Fintype.card V * (Fintype.card V+1) := by
    rw [card_univ,Fintype.card_prod,Fintype.card_option]
  apply sum_bound hn
  intro u _
  have h := single_le_sum (s := univ) (f := fun v => ∑ c ∈ L v, Nat.clog 2 c)
    (fun _ _ => Nat.zero_le _) (mem_univ u.1)
  unfold splitList
  split
  · rename_i hu
    have he := Fintype.mem_piFinset.mp i.property u.1
    rw [if_pos hu] at he
    rw [sum_singleton]
    exact (single_le_sum (f := Nat.clog 2) (fun _ _ => Nat.zero_le _) he).trans h
  · split
    · exact h
    · simp

def copyMass (m r : ℕ) := branchN m + m*(m+1)*m + branchK m r + m + (r+1+m)

lemma copy_mass {m r : ℕ} (h : listMass G L β ε δ ≤ m) (hr : Fintype.card (Branch S L) ≤ r)
    (i : Branch S L) :
    listMass (splitGraph G S) (splitList S L i.val) (splitFactor β) ε (splitError S L δ) ≤
      copyMass m r := by
  unfold listMass at h ⊢
  have hn : Fintype.card V ≤ m := by unfold listSize at h; omega
  have hl : listSize G L ≤ m := by omega
  have hk : dataWidth G β ε δ ≤ m := by omega
  have hp : publicWidth L ≤ m := by omega
  have h1 : branchN (listSize G L) ≤ branchN m := by unfold branchN; gcongr
  have h2 : branchK (dataWidth G β ε δ) (Fintype.card (Branch S L)) ≤ branchK m r := by
    unfold branchK; omega
  have h3 : Nat.clog 2 (invUp (splitError S L δ)) ≤ r+1+m :=
    (risk_mono (δ := δ) (Fintype.card (Branch S L))).trans (by omega)
  have h4 := (copy_size G S L i).trans h1
  have h5 := (copy_width G S L β ε δ).trans h2
  have h6 := (copy_public S L i).trans
    (Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.succ_le_succ hn)) hp)
  have h7 : invUp ε ≤ m := by omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h4 h6) h5) h7) h3

lemma costed_prefix {ι : Type*} (L : ι → Finset ℕ) {s t : Finset ι}
    (h : s ⊆ t) (hne : ∀ i ∈ t, (L i).Nonempty) :
    (∏ i ∈ s, (L i).card) ≤ ∏ i ∈ t, (L i).card :=
  prod_le_prod_of_subset_of_one_le' h (fun i hi _ => card_pos.mpr (hne i hi))

end
end Bit.Work
