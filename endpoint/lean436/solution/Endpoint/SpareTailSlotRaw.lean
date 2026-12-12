import Endpoint.HistoryState

/-! # Weighted report masses incident to one prescribed slot -/

open Finset
open scoped Classical

noncomputable section

namespace Endpoint.Reports

variable {V : Type*} [DecidableEq V] {c : ℝ}

private lemma pair_count (H : Finset V) (v : V) :
    ((H.powersetCard 2).filter fun P => v ∈ P).card ≤ H.card - 1 := by
  by_cases hv : v ∈ H
  · rw [← card_erase_of_mem hv]
    let S := (H.powersetCard 2).filter fun P => v ∈ P
    have hs : S ⊆ (H.erase v).image (fun j => ({v,j} : Finset V)) := by
      intro P hP
      obtain ⟨hP',hp⟩ := mem_filter.mp hP
      obtain ⟨hph,hpc⟩ := mem_powersetCard.mp hP'
      obtain ⟨j,hj⟩ := card_eq_one.mp (show (P.erase v).card = 1 by
        rw [card_erase_of_mem hp,hpc])
      have he := mem_erase.mp (show j ∈ P.erase v by rw [hj]; simp)
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨he.1,hph he.2⟩,by
        rw [← hj,insert_erase hp]⟩
    exact (card_le_card hs).trans card_image_le
  · have he : ((H.powersetCard 2).filter fun P => v ∈ P) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      exact hv ((mem_powersetCard.mp (mem_filter.mp hP).1).1 (mem_filter.mp hP).2)
    simp [he]

lemma incident_pair (H N : Finset V) (v : V) :
    (∑ P ∈ H.powersetCard 2 with v ∈ P, ∑ t ∈ N.powerset,
      pairWeight (H.card + N.card) t.card) ≤ 2 := by
  let b := ∑ t ∈ N.powerset, pairWeight (H.card + N.card) t.card
  have hb : 0 ≤ b := sum_nonneg fun _ _ => pairWeight_nonneg _ _
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pair_count H v)) hb) ?_
  rcases H.card.eq_zero_or_pos with hj|hj
  · simp [hj]
  have hc : (0 : ℝ) < H.card := by exact_mod_cast hj
  have h := pairMass_eq H N
  rw [pairMass,sum_const,nsmul_eq_mul,card_powersetCard,Nat.cast_choose_two,
    Nat.cast_sub hj,Nat.cast_one] at h
  rw [Nat.cast_sub hj,Nat.cast_one]
  apply le_of_mul_le_mul_left _ hc
  change _ * (_ * b) ≤ _
  calc
    _ = 2 * (((H.card : ℝ) - 1) * (1 - (1/2 : ℝ)^H.card)) := by
      rw [← h]
      unfold b
      ring
    _ ≤ 2 * (((H.card : ℝ) - 1) * 1) := by
      have hh : (1 : ℝ) ≤ H.card := by exact_mod_cast hj
      gcongr
      exact sub_le_self _ (by positivity)
    _ ≤ _ := by linarith

private lemma single_exact (hc : Real.exp c ≤ 3/2) (k : ℕ) :
    w k * Real.exp (c*k) ≤ 2 := by
  rw [mul_comm c,Real.exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos c).le hc k)
    (w_nonneg k)) ?_
  have hk : (k : ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hn := le_abs_self ((-1 : ℝ)^k)
  rw [abs_neg_one_pow] at hn
  rw [w,div_pow]
  field_simp
  linarith

omit [DecidableEq V] in
private lemma bernoulli_sum (H : Finset V) :
    (∑ P ∈ H.powerset, (3/4 : ℝ)^P.card * (1/4 : ℝ)^(H.card - P.card)) = 1 := by
  rw [sum_powerset_apply_card (fun k => (3/4 : ℝ)^k * (1/4 : ℝ)^(H.card-k))]
  simp only [nsmul_eq_mul, mul_comm (↑(H.card.choose _) : ℝ), ← add_pow]
  norm_num

omit [DecidableEq V] in
lemma weighted_exact (hc : Real.exp c ≤ 3/2) (H N : Finset V) :
    (∑ P ∈ H.powerset, ∑ t ∈ N.powerset, exactWeight (H.card + N.card)
      P.card t.card * Real.exp (c*P.card)) ≤ 2 := by
  let B (H P : Finset V) := (3/4 : ℝ)^P.card * (1/4 : ℝ)^(H.card - P.card)
  calc
    _ ≤ ∑ P ∈ H.powerset, ∑ t ∈ N.powerset, B H P * B N t * 2 := by
      refine sum_le_sum fun P hP => sum_le_sum fun t ht => ?_
      have h₁ := card_le_card (mem_powerset.mp hP)
      have h₂ := card_le_card (mem_powerset.mp ht)
      have h : H.card + N.card - (P.card+t.card) = (H.card-P.card)+(N.card-t.card) := by omega
      rw [exactWeight,h,pow_add,pow_add]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (single_exact hc P.card)
        (show 0 ≤ B H P * B N t by unfold B; positivity))
      unfold B
      ring
    _ = 2 := by
      unfold B
      simp_rw [← sum_mul,← mul_sum,bernoulli_sum]
      norm_num
      exact bernoulli_sum H

end Endpoint.Reports
