import Potts.Counting.FinalTape
/-! A fair-tape sum of estimates. The empty index set is allowed. -/
open Finset Potts Potts.Final
noncomputable section
namespace Thermal.Exceptions

def Estimate (m : ℕ) (f : (Fin m → Bool) → ℝ) (z η δ : ℝ) :=
  0 ≤ z ∧ (z = 0 → ∀ w, f w = 0) ∧ (0 < z → ∀ w, 0 < f w) ∧
    1 - δ ≤ tapeProb (fun w => |f w - z| ≤ η * z)

variable {I : Type} [Fintype I] (len : I → ℕ)
  (a : (i : I) → (Fin (len i) → Bool) → ℝ) (z : I → ℝ) {η δ : ℝ}

def total (w : Fin (∑ i, len i) → Bool) :=
  ∑ i, a i (splitTape len w i)

lemma add_estimates (hd : 0 ≤ δ)
    (h : ∀ i, Estimate (len i) (a i) (z i) η (δ / (Fintype.card I + 1))) :
    Estimate (∑ i, len i) (total len a) (∑ i, z i) η δ := by
  have hn : ∀ i ∈ (univ : Finset I), 0 ≤ z i := fun i _ => (h i).1
  refine ⟨sum_nonneg hn,?_,?_,?_⟩
  · intro he w
    exact sum_eq_zero fun i hi => (h i).2.1 ((sum_eq_zero_iff_of_nonneg hn).mp he i hi) _
  · intro hp w
    refine sum_pos' (fun i _ => ?_) ?_
    · rcases (h i).1.eq_or_lt with he|he
      · exact ((h i).2.1 he.symm _).ge
      · exact ((h i).2.2.1 he _).le
    · have he : ∃ i, 0 < z i := by
        by_contra! hle
        exact (not_le.mpr hp) (sum_nonpos fun i _ => hle i)
      obtain ⟨i,hi⟩ := he
      exact ⟨i,mem_univ i,(h i).2.2.1 hi _⟩
  · have hb : ∑ _ : I, δ / ((Fintype.card I : ℝ) + 1) ≤ δ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    have hu := tapeProb_splitTape_union len (fun i w => |a i w - z i| ≤ η * z i)
      (d := fun _ => δ / ((Fintype.card I : ℝ) + 1)) fun i => (h i).2.2.2
    refine (sub_le_sub_left hb 1).trans (hu.trans (tapeProb_mono fun w hw => ?_))
    rw [total,← sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hw i)

end Thermal.Exceptions
