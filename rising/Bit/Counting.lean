import Bit.Global
import Thermal.SumTape
/-! Probability, sign and random-bit claims for the integer schedule. -/
open Potts Potts.Final Finset Thermal.Exceptions
noncomputable section
namespace Bit

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ} {β : Sym2 V → ℚ} {ε δ : ℚ} {N E D : ℕ}

theorem counted (h : Control G p ε δ N E D) (hA : ∀ v, A v ⊆ range p)
    (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ((A i).card : ℚ)) :
    Estimate (finalLen G A p β ε δ) (finalAlg G A p β ε δ) (trueZ G β A) ε δ ∧
    finalLen G A p β ε δ ≤ tapeBound N E D := by
  have he (h0 : trueZ G β A = 0) : Rotor.rotorTest (zeroGraph G β) A = false := by
    cases hx : Rotor.rotorTest (zeroGraph G β) A
    · rfl
    · exact absurd ((rotorTest_zeroGraph_iff hb hs).mp hx) (by rw [h0]; exact lt_irrefl 0)
  have hz := trueZ_nonneg (A := A) hb
  refine ⟨⟨hz,fun h0 => finalAlg_of_rotorTest_false (he h0),
    fun ht => finalAlg_pos hb hs h.epos h.eone ht,?_⟩,h.tape⟩
  rcases hz.eq_or_lt with h0|hp
  · refine le_of_le_of_eq ?_ (tapeProb_of_forall fun w => ?_).symm
    · have : 0 < (δ:ℝ) := by exact_mod_cast h.dpos
      linarith
    · rw [finalAlg_of_rotorTest_false (he h0.symm),← h0]
      simp
  · exact finalAlg_success hA hb hs h.epos h.eone h.dpos h.done hp

def unionSize (A : V → Finset ℕ) := (univ.biUnion A).card

def listSize (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) :=
  Fintype.card V + G.edgeFinset.card + (∑ i, (A i).card) + 2

def listBits (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (β : Sym2 V → ℚ)
    (ε δ : ℚ) := finalLen G (namesList A) (unionSize A) β ε δ

def listRun (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (β : Sym2 V → ℚ)
    (ε δ : ℚ) := finalAlg G (namesList A) (unionSize A) β ε δ

theorem list_count (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ((A i).card : ℚ))
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1) :
    (Rotor.rotorTest (zeroGraph G β) A = true ↔ 0 < trueZ G β A) ∧
    Estimate (listBits G A β ε δ) (listRun G A β ε δ) (trueZ G β A) ε δ ∧
    listBits G A β ε δ ≤ tapeBound (listSize G A) (invUp ε) (Nat.clog 2 (invUp δ)) := by
  have h : Control G (unionSize A) ε δ (listSize G A) (invUp ε) (Nat.clog 2 (invUp δ)) :=
    ⟨Nat.add_le_add_right (Nat.add_le_add_left (card_nameSet_le A) _) _,le_rfl,le_rfl,
      he,he1,hd,hd1⟩
  refine ⟨rotorTest_zeroGraph_iff hb hs,?_⟩
  have hL (i : V) : ∑ e ∈ G.incidenceFinset i, (1 - β e) ≤ ((namesList A i).card : ℚ) := by
    rw [card_namesList]
    exact hs i
  have ha := counted h (namesList_subset A) hb hL
  rw [trueZ_namesList] at ha
  exact ha

end Bit
#print axioms Bit.list_count
