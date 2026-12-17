import Bit.Counting
import NoSpare.Ordinary
/-! Binary palettes use the deterministic union-bound shortcut before materializing lists. -/
open Potts Potts.Final Finset Thermal.Exceptions
noncomputable section
namespace Bit
variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (ε δ : ℚ)

def count : ℝ :=
  (((Fintype.piFinset (fun _ : V => range q)).filter
    fun x => ∀ i j, G.Adj i j → x i ≠ x j).card : ℝ)

private theorem card_eq :
    trueZ G (fun _ => 0) (fun _ => range q) = count G q := by
  unfold trueZ count
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases h : ∀ i j, G.Adj i j → x i ≠ x j
  · have hempty : mono G x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hp := Potts.Counting.mem_mono_mk.mp (show s(u,v) ∈ Potts.mono G x from he)
        exact h u v hp.1 hp.2
    rw [if_pos h, hempty, Finset.prod_empty]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,j,hij,he⟩ := h
    apply Finset.prod_eq_zero (i := s(i,j))
    · exact Potts.Counting.mem_mono_mk.mpr ⟨hij, he⟩
    · simp



structure Procedure where
  bits : ℕ
  run : (Fin bits → Bool) → ℝ

def ordinary : Procedure :=
  if 2 * (G.edgeFinset.card : ℚ) < ε * q then
    ⟨0, fun _ => (q : ℝ) ^ Fintype.card V⟩
  else
    ⟨finalLen G (fun _ => range q) q (fun _ => 0) ε δ,
      finalAlg G (fun _ => range q) q (fun _ => 0) ε δ⟩

def countSize := Fintype.card V + G.edgeFinset.card + 2 * G.edgeFinset.card * invUp ε + 2

omit [DecidableEq V] in
lemma palette_bound (hε : 0 < ε) (h : ¬ 2 * (G.edgeFinset.card : ℚ) < ε * q) :
    q ≤ 2 * G.edgeFinset.card * invUp ε := by
  have hq : (q:ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) * invUp ε := by
    have h1 : (q:ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) / ε :=
      (le_div_iff₀ hε).mpr (by rw [mul_comm]; exact le_of_not_gt h)
    apply h1.trans
    simpa only [← mul_div_assoc,mul_one,invUp] using
      mul_le_mul_of_nonneg_left (Nat.le_ceil (1/ε)) (show 0 ≤ 2 * (G.edgeFinset.card : ℚ) by positivity)
  exact_mod_cast hq

set_option maxHeartbeats 650000 in
theorem coloring_count (hΔ : G.maxDegree ≤ q)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Estimate (ordinary G q ε δ).bits (ordinary G q ε δ).run (count G q) ε δ ∧
    (ordinary G q ε δ).bits ≤ tapeBound (countSize G ε) (invUp ε) (Nat.clog 2 (invUp δ)) := by
  have he : (0 : ℝ) < ε := by exact_mod_cast hε
  have he' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  by_cases h : 2 * (G.edgeFinset.card : ℚ) < ε * q
  · have hh : ordinary G q ε δ = ⟨0,fun _ => (q:ℝ)^Fintype.card V⟩ := if_pos h
    rw [hh]
    have hq : 2 * (G.edgeFinset.card : ℝ) < (ε : ℝ) * q := by exact_mod_cast h
    have ha : |(q : ℝ) ^ Fintype.card V - count G q| ≤ (ε : ℝ) * count G q :=
      NoSpare.Ordinary.large_palette (G := G) he he' hq
    have hpos : (0 : ℝ) < q := pos_of_mul_pos_right
      (lt_of_le_of_lt (by positivity) hq) he.le
    have hp : 0 < (q : ℝ) ^ Fintype.card V := by positivity
    refine ⟨⟨Nat.cast_nonneg _,?_,fun _ _ => hp,?_⟩,Nat.zero_le _⟩
    · intro h0 _
      rw [h0, sub_zero, abs_of_pos hp, mul_zero] at ha
      exact (hp.not_ge ha).elim
    · apply le_trans (sub_le_self 1 hd.le)
      exact (tapeProb_of_forall (E := fun _ : Fin 0 → Bool =>
        |(q:ℝ)^Fintype.card V - count G q| ≤ (ε:ℝ)*count G q) fun _ => ha).ge
  · have hh : ordinary G q ε δ = ⟨finalLen G (fun _ => range q) q (fun _ => 0) ε δ,
        finalAlg G (fun _ => range q) q (fun _ => 0) ε δ⟩ := if_neg h
    rw [hh]
    have hL : ∀ v, ∑ _e ∈ G.incidenceFinset v, (1 - (0 : ℚ)) ≤ ((range q).card : ℚ) := by
      intro v
      simpa only [sub_zero, sum_const, nsmul_eq_mul, mul_one,
        SimpleGraph.card_incidenceFinset_eq_degree, card_range, Nat.cast_le] using
        (G.degree_le_maxDegree v).trans hΔ
    have hb := palette_bound G q ε hε h
    have hc : Control G q ε δ (countSize G ε) (invUp ε) (Nat.clog 2 (invUp δ)) :=
      ⟨Nat.add_le_add_right (Nat.add_le_add_left hb _) _,le_rfl,le_rfl,hε,hε1,hδ,hδ1⟩
    rw [← card_eq]
    exact counted (A := fun _ => range q) (β := fun _ => 0) hc
      (fun _ => Subset.rfl) (fun _ _ => ⟨le_rfl,zero_le_one⟩) hL

end Bit
#print axioms Bit.coloring_count
