import Bit.Encoding
import Bit.ResultWidth
import Bit.Coloring
/-! End-to-end rational output, including binary palettes and exact support. -/
open Finset Potts Potts.Final Thermal.Exceptions
noncomputable section
namespace Bit
structure Program where
  length : ℕ
  eval : Wire.Bits length → ℚ

def Program.real (P : Program) : Procedure := ⟨P.length,fun w => P.eval w⟩

def Guarantee (P : Program) (z : ℝ) (ε δ : ℚ) (N K : ℕ) : Prop :=
  Estimate P.real.bits P.real.run z ε δ ∧
  P.length ≤ tapeBound N (invUp ε) (Nat.clog 2 (invUp δ)) ∧
  ∀ w, Fits (resultWidth N (invUp ε) K + N*K) (P.eval w)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (β : Sym2 V → ℚ) (q : ℕ) (ε δ : ℚ)

def listProgram : Program :=
  ⟨listBits G A (sparse G β) ε δ,
    qFinal G (namesList A) (unionSize A) (sparse G β) ε δ⟩

def colorProgram : Program :=
  if 2 * (G.edgeFinset.card : ℚ) < ε * q then
    ⟨0,fun _ => (q:ℚ) ^ Fintype.card V⟩
  else
    ⟨finalLen G (fun _ => range q) q (fun _ => 0) ε δ,
      qFinal G (fun _ => range q) q (fun _ => 0) ε δ⟩

def colorWidth (q : ℕ) (ε δ : ℚ) := Nat.clog 2 q + height ε + height δ

variable {G A β q ε δ}

theorem list_rational (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, ∑ e ∈ G.incidenceFinset i, (1-β e) ≤ ((A i).card:ℚ))
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1) :
    (decideLists (zeroGraph G β) A = true ↔ 0 < trueZ G β A) ∧
    Guarantee (listProgram G A β ε δ) (trueZ G β A) ε δ (listSize G A) (dataWidth G β ε δ) := by
  have h : Control G (unionSize A) ε δ (listSize G A) (invUp ε) (Nat.clog 2 (invUp δ)) :=
    ⟨Nat.add_le_add_right (Nat.add_le_add_left (card_nameSet_le A) _) _,le_rfl,le_rfl,
      he,he1,hd,hd1⟩
  have hL (i : V) : ∑ e ∈ G.incidenceFinset i, (1 - sparse G β e) ≤
      ((namesList A i).card : ℚ) := by
    rw [card_namesList,sparse_spare]
    exact hs i
  have hu := counted h (namesList_subset A) (sparse_factor hb) hL
  rw [trueZ_namesList,sparse_Z] at hu
  obtain ⟨h1,_,h2⟩ := data_fits G β ε δ
  refine ⟨(zero_ok hb hs).symm ▸ rotorTest_zeroGraph_iff hb hs,?_,hu.2,
    fun w => (final_fits h h1 h2 w).mono (Nat.le_add_right ..)⟩
  have hf : (listProgram G A β ε δ).real.run = listRun G A (sparse G β) ε δ :=
    funext fun w => final_cast (sparse_factor hb) hL w
  rw [hf]
  exact hu.1

theorem ordinary_spare (hΔ : G.maxDegree ≤ q) (v : V) :
    ∑ _e ∈ G.incidenceFinset v, (1 - (0 : ℚ)) ≤ ((range q).card : ℚ) := by
  simpa only [sub_zero, sum_const, nsmul_eq_mul, mul_one,
    SimpleGraph.card_incidenceFinset_eq_degree, card_range, Nat.cast_le] using
    (G.degree_le_maxDegree v).trans hΔ

theorem color_eq (hΔ : G.maxDegree ≤ q) :
    (colorProgram G q ε δ).real = ordinary G q ε δ := by
  unfold colorProgram ordinary
  split
  · simp [Program.real]
  · have h : ∀ _e ∈ G.edgeFinset, 0 ≤ (0:ℚ) ∧ (0:ℚ) ≤ 1 := fun _ _ => ⟨le_rfl,zero_le_one⟩
    unfold Program.real
    congr 1
    funext w
    exact final_cast (A := fun _ => range q) h (ordinary_spare hΔ) w

omit [DecidableEq V] in
theorem ordinary_control (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (h : ¬2 * (G.edgeFinset.card : ℚ) < ε * q) :
    Control G q ε δ (countSize G ε) (invUp ε) (Nat.clog 2 (invUp δ)) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add_left (palette_bound G q ε he h) _) _,
    le_rfl,le_rfl,he,he1,hd,hd1⟩

theorem color_rational (hΔ : G.maxDegree ≤ q)
    (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ < 1) :
    Guarantee (colorProgram G q ε δ) (count G q) ε δ (countSize G ε) (colorWidth q ε δ) := by
  have hc := coloring_count G q ε δ hΔ he he1 hd hd1
  rw [← color_eq hΔ] at hc
  refine ⟨hc.1,hc.2,?_⟩
  by_cases h : 2 * (G.edgeFinset.card : ℚ) < ε * q
  · rw [colorProgram,if_pos h]
    intro w
    have hn : Fintype.card V ≤ countSize G ε := by unfold countSize; omega
    have hk : Nat.clog 2 q ≤ colorWidth q ε δ := by unfold colorWidth; omega
    exact ((Fits.binary q).pow _).mono ((Nat.mul_le_mul hn hk).trans (Nat.le_add_left ..))
  · rw [colorProgram,if_neg h]
    have hK : Fits (colorWidth q ε δ) ε := (Fits.input _).mono (by unfold colorWidth; omega)
    intro w
    exact (final_fits (A := fun _ => range q) (β := fun _ => 0)
      (ordinary_control he he1 hd hd1 h) hK (fun _ => Fits.zero.mono (Nat.zero_le _)) w).mono
        (Nat.le_add_right ..)

end Bit
#print axioms Bit.list_rational
#print axioms Bit.color_rational
