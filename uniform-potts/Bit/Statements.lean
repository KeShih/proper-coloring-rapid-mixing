import Bit.Family

/-! Uniform polynomial bounds for binary palettes and rational list inputs.
The sign of the answer is exact on every tape. Reading the all-zero
tape gives a deterministic support algorithm under the same time bound. -/
open Finset Potts Potts.Final Thermal.Exceptions
namespace Bit.Work
noncomputable section

def decideSupport (P : Machine) := decide (0 < (P.run (fun _ => false)).out)

theorem support_iff {P : Machine} {z : ℝ} {ε δ : ℚ} {m b : ℕ}
    (h : Scheme P z ε δ m b) : decideSupport P = true ↔ 0 < z := by
  have hq : decideSupport P = true ↔ 0 < P.erase.real.run (fun _ => false) := by
    unfold decideSupport
    rw [decide_eq_true_eq]
    exact (Rat.cast_pos (K := ℝ)).symm
  rw [hq]
  rcases h.1.1.eq_or_lt with h0|hp
  · rw [h.1.2.1 h0.symm,← h0]
  · exact iff_of_true (h.1.2.2.1 hp _) hp

def Certified (P : Machine) (z : ℝ) (ε δ : ℚ) (m B : ℕ) : Prop :=
  (decideSupport P = true ↔ 0 < z) ∧ Scheme P z ε δ m B

lemma Scheme.certified {P : Machine} {z : ℝ} {ε δ : ℚ} {m b : ℕ}
    (h : Scheme P z ε δ m b) : Certified P z ε δ m b :=
  ⟨support_iff h,h⟩

/-- The polynomial is fixed before the instance, error, confidence
and random bits. The palette size is charged in binary. -/
theorem theoremC :
    ∃ a d : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (ε δ : ℚ), G.maxDegree ≤ q →
      0 < ε → ε < 1 → 0 < δ → δ < 1 →
      let m := colorMass G q ε δ
      Certified (colorMachine G q ε δ) (count G q) ε δ m (a*(m+1)^d) := by
  have hp : Poly paletteMass := Poly.var.add (((Poly.const 2).mul Poly.var).mul Poly.var)
  obtain ⟨a,d,h⟩ := joint_poly Poly.var hp
  refine ⟨a,d,?_⟩
  intro V _ _ G _ q ε δ hq he he1 hd hd1
  exact (scheme_mono (color_scheme hq he he1 hd hd1) (h _)).certified

/-- Polynomial worst-case cost in the explicit list encoding,
rational bit lengths, inverse accuracy and logarithmic confidence. -/
theorem theoremFi :
    ∃ a d : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ) (β : Sym2 V → ℚ)
      (ε δ : ℚ), (∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) →
      (∀ i, ∑ e ∈ G.incidenceFinset i, (1-β e) ≤ ((A i).card:ℚ)) →
      0 < ε → ε < 1 → 0 < δ → δ < 1 →
      let m := listMass G A β ε δ
      Certified (listMachine G A β ε δ) (trueZ G β A) ε δ m (a*(m+1)^d) := by
  obtain ⟨a,d,h⟩ := joint_poly Poly.var Poly.var
  refine ⟨a,d,?_⟩
  intro V _ _ G _ A β ε δ hb hs he he1 hd hd1
  exact (scheme_mono (list_scheme hb hs he he1 hd hd1) (h _)).certified

end
end Bit.Work
#print axioms Bit.Work.theoremC
#print axioms Bit.Work.theoremFi
