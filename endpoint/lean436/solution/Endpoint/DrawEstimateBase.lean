import Endpoint.JointReportParent

/-! # The restricted base report retains at least one unit of mass -/

open Finset
namespace Endpoint

variable {V C : Type*} [DecidableEq V] {s : Finset V} {ρ : ℝ}

namespace Thinning

lemma avg_member (hρ : 0 < ρ) {i : V} (hi : i ∈ s) :
    avg s ρ (fun R => if i ∈ R then 1 else 0) = ρ := by
  have h := avg_sample s ρ hρ (singleton_subset_iff.mpr hi) (empty_subset _)
    (by simp) ρ 0
  simp only [card_singleton, pow_one, card_empty, pow_zero, mul_one, sub_zero, one_pow] at h
  refine Eq.trans ?_ h
  unfold avg
  refine sum_congr rfl fun R _ => congrArg (prob s ρ R * ·) ?_
  dsimp only
  by_cases hr : i ∈ R
  · have hnot : ∀ j ∈ s \ R, j ≠ i := fun j hj he => (mem_sdiff.mp hj).2 (he ▸ hr)
    simp [sample,hr,div_self hρ.ne',prod_eq_one (s := s \ R)
      (f := fun j => if j = i then (0 : ℝ) else 1) (fun j hj => if_neg (hnot j hj))]
  · have hzero : (∏ j ∈ s \ R, if j ∈ ({i} : Finset V) ∪ ∅ then (0 : ℝ) else 1) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨hi,hr⟩) (by simp)
    rw [if_neg hr,sample,hzero,mul_zero]

theorem avg_card (s : Finset V) (hρ : 0 < ρ) :
    avg s ρ (fun R => (R.card : ℝ)) = ρ * s.card := by
  calc
    _ = avg s ρ (fun R => ∑ i ∈ s, if i ∈ R then (1 : ℝ) else 0) := by
      unfold avg
      refine sum_congr rfl fun R hR => congrArg (prob s ρ R * ·) ?_
      dsimp only
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hR)]
      simp
    _ = ∑ i ∈ s, avg s ρ (fun R => if i ∈ R then 1 else 0) := by
      simp only [avg,mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [sum_congr rfl (fun _ hi => avg_member hρ hi),sum_const,nsmul_eq_mul,mul_comm]

end Thinning

namespace JointReport
open Thinning ReportLaw Erasure

variable [Fintype V] [Fintype C] [DecidableEq C]

/-- Markov's estimate for the restricted mask. The mean size is at most
half the threshold, and each retained base report weighs at least two. -/
theorem one_le_u_base (x : V → Option C) (realSlots : Finset V)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hs : s.card + 2 ≤ Fintype.card C) :
    1 ≤ u s ρ x realSlots base := by
  let b := ρ * (Fintype.card C : ℝ)
  have hb : 0 < b := mul_pos hρ (Nat.cast_pos.mpr (by omega))
  have hm : ρ * (s.card : ℝ) ≤ b :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hρ.le
  have h : 2 * b ≤ ρ * s.card + u s ρ x realSlots base * b := by
    rw [← avg_card s hρ,u,← avg_mul,← avg_const s ρ (2 * b)]
    simp only [avg,← sum_add_distrib,← mul_add]
    refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg s ρ hρ.le hρ'.le _)
    rw [restrictedMass, if_pos (by intro v; rfl), restrictedWeight, uncapped,
      mul_assoc (2 : ℝ) ρ, ← show b = ρ * Fintype.card C from rfl]
    split
    · have hw : (2 : ℝ) ≤ ((Fintype.card C - s.card : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ Fintype.card C - s.card by omega)
      exact (mul_le_mul_of_nonneg_right hw hb.le).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · rename_i ht
      simpa using (le_of_not_ge ht)
  apply (mul_le_mul_iff_of_pos_right hb).mp
  linarith

end JointReport
end Endpoint
