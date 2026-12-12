import Endpoint.ScoreSlots

/-! # Mass of the non-pair reports in a full mask -/

open Finset

namespace Endpoint.Thinning
open ReportLaw ScoreSlots

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]

omit [Fintype V] in
private lemma empty_sample_le (s Q : Finset V) (j : V) :
    sample s (7/8) Q {j} ∅ 1 0 ≤ 2 := by
  simp only [sample, mem_singleton, notMem_empty, if_false, zero_div, sub_zero,
    union_empty, prod_ite_eq']
  split_ifs <;> norm_num

private lemma empty_family_le (s Q : Finset V) (x : V → Option C) :
    (∑ j : V, fullMass s (7/8) x Q (.inr (.inl j))) ≤ 2 * (s.card : ℝ) := by
  calc
    _ = ∑ j ∈ s, fullMass s (7/8) x Q (.inr (.inl j)) := by
      symm
      exact sum_subset (subset_univ _) (fun j _ hj => by simp [fullMass, fullWeight, hj])
    _ ≤ ∑ _ ∈ s, (2 : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      simp only [fullMass, fullWeight, if_pos hj]
      split
      · exact empty_sample_le s Q j
      · norm_num
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

private lemma exact_family_le (s Q : Finset V) (x : V → Option C) (c : C) :
    (∑ e : Finset V × Finset V, fullMass s (7/8) x Q (.inr (.inr (c,false,e)))) ≤ 4 := by
  let z : V → C := fun _ => c
  have he : readSlots x ∅ z = x := by ext i; simp [readSlots]
  refine le_trans ?_ (exact_bound s Q ∅ x z c)
  apply sum_le_sum
  intro e _
  have hb : 1 ≤ length (exactIndex c e) := by
    unfold length
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h := le_mul_of_one_le_left (raw_nonneg s Q ∅ x z (exactIndex c e)) hb
  rw [raw,he] at h ⊢
  exact h

/-- The base, empty tests and exact records cost at most one, two and
four copies of the palette size, respectively. -/
theorem full_nonpair (s Q : Finset V) (x : V → Option C) (hs : s.card ≤ Fintype.card C) :
    fullMass s (7/8) x Q (.inl ()) +
      (∑ j : V, fullMass s (7/8) x Q (.inr (.inl j))) +
      (∑ c : C, ∑ e : Finset V × Finset V,
        fullMass s (7/8) x Q (.inr (.inr (c,false,e)))) ≤ 7 * Fintype.card C := by
  have h₀ : fullMass s (7/8) x Q (.inl ()) ≤ (Fintype.card C : ℝ) := by
    simp only [fullMass, fullWeight]
    split
    · exact_mod_cast Nat.sub_le _ _
    · exact Nat.cast_nonneg _
  have h₁ := empty_family_le s Q x
  have h₂ := sum_le_sum (s := univ) (fun c _ => exact_family_le s Q x c)
  rw [sum_const,card_univ,nsmul_eq_mul] at h₂
  linarith only [h₀,h₁,h₂,show (s.card : ℝ) ≤ Fintype.card C by exact_mod_cast hs]

end Endpoint.Thinning
