import Endpoint.ThinningMomentLip

/-! # Variation of restricted report totals on a fixed mask -/

open Finset
namespace Endpoint.Thinning

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]

/-- Delete a differing slot from both assignments. The remaining mask sees
the same assignment once all disagreements have been removed. -/
private theorem uncapped_variation (s r R : Finset V) (x x' : V → Option C) {ρ : ℝ}
    (hR : R ⊆ s) (hr : 0 < ρ) (hr' : ρ ≤ 1) (he : ∀ i, i ∉ r → x i = x' i) :
    |(∑ y, uncappedMass s ρ x r R y) - ∑ y, uncappedMass s ρ x' r R y| ≤
      (2 * (4 / ρ ^ 2 + 4 / ρ ^ 3)) * (((R ∩ r).filter fun i => x i ≠ x' i).card : ℝ) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : ∀ i ∈ R, x i = x' i
    · have hh (c : C) : Reports.holders R x c = Reports.holders R x' c := by
        ext i
        by_cases hi : i ∈ R
        · simp [Reports.holders,hi,h i hi]
        simp [Reports.holders,hi]
      rw [uncappedMass_sum s ρ x r R hR,uncappedMass_sum s ρ x' r R hR]
      simp only [hh,sub_self,abs_zero]
      positivity
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    have hir : i ∈ r := by_contra fun hn => hx (he i hn)
    have hs := (erase_subset i R).trans hR
    have hdiff :
        ((R.erase i ∩ r).filter fun j => x j ≠ x' j) =
          ((R ∩ r).filter fun j => x j ≠ x' j).erase i := by
      ext j
      simp only [mem_filter,mem_inter,mem_erase]
      tauto
    have hin : i ∈ (R ∩ r).filter fun j => x j ≠ x' j :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨hi,hir⟩,hx⟩
    have hc := card_erase_add_one hin
    have hb := ih (R.erase i) (erase_ssubset hi) hs
    rw [hdiff] at hb
    have h₁ := uncappedMass_insert s ρ x r hr hr' hs (hR hi) (notMem_erase i R)
    have h₂ := uncappedMass_insert s ρ x' r hr hr' hs (hR hi) (notMem_erase i R)
    rw [insert_erase hi] at h₁ h₂
    rw [← hc,Nat.cast_add,Nat.cast_one]
    exact (abs_sub_le _ _ _).trans <| (add_le_add h₁
      ((abs_sub_le _ _ _).trans (add_le_add hb ((abs_sub_comm ..).trans_le h₂)))).trans_eq
        (by ring)

/-- The mask-size cutoff is independent of the assignment. -/
theorem restricted_variation (s r R : Finset V) (x x' : V → Option C) {ρ : ℝ}
    (hR : R ⊆ s) (hr : 0 < ρ) (hr' : ρ ≤ 1) (he : ∀ i, i ∉ r → x i = x' i) :
    |(∑ y, restrictedMass s ρ x r R y) - ∑ y, restrictedMass s ρ x' r R y| ≤
      (2 * (4 / ρ ^ 2 + 4 / ρ ^ 3)) * (((R ∩ r).filter fun i => x i ≠ x' i).card : ℝ) := by
  by_cases h : (R.card : ℝ) ≤ 2 * ρ * Fintype.card C
  · simpa only [restrictedMass, restrictedWeight, if_pos h, uncappedMass]
      using uncapped_variation s r R x x' hR hr hr' he
  simp only [restrictedMass, restrictedWeight, if_neg h, ite_self, sum_const_zero,
    sub_self, abs_zero]
  positivity

end Endpoint.Thinning
