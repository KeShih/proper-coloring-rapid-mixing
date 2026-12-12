import Endpoint.ThinningExpectCard

/-! # Pairs retained after truncating a Bernoulli mask -/

open Finset

namespace Endpoint.Thinning

variable {V : Type*} [DecidableEq V] {P D U : Finset V} {δ q r : ℝ}

/-- First moment restricted to masks containing a prescribed set.
The identity also holds when that event has probability zero. -/
theorem avg_subset_size (h : P ⊆ U) (δ : ℝ) :
    avg U δ (fun R => if P ⊆ R then (R.card : ℝ) else 0) =
      ((P.card : ℝ) + ((U \ P).card : ℝ) * δ) * δ ^ P.card := by
  have hc (R : Finset V) (hR : R ⊆ U) :
      (if P ⊆ R then (R.card : ℝ) else 0) =
      ∑ i ∈ U, if insert i P ⊆ R then (1 : ℝ) else 0 := by
    by_cases hm : P ⊆ R
    · have he : U.filter (fun i => insert i P ⊆ R) = R := by
        ext i
        simp only [mem_filter, insert_subset_iff, hm, and_true]
        exact ⟨And.right, fun hi => ⟨hR hi, hi⟩⟩
      rw [if_pos hm, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
    · simp [insert_subset_iff, hm]
  calc
    _ = ∑ R ∈ U.powerset, ∑ i ∈ U,
        prob U δ R * (if insert i P ⊆ R then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun R hR => ?_
      dsimp only
      rw [hc R (mem_powerset.mp hR), mul_sum]
    _ = ∑ i ∈ U, δ ^ (insert i P).card := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => avg_subset_indicator (insert_subset hi h) δ
    _ = _ := by
      rw [← sum_sdiff h]
      have hx : (∑ i ∈ U \ P, δ ^ (insert i P).card) =
          ∑ _i ∈ U \ P, δ ^ P.card * δ := by
        exact sum_congr rfl fun i hi => by rw [card_insert_of_notMem (mem_sdiff.mp hi).2, pow_succ]
      have hy : (∑ i ∈ P, δ ^ (insert i P).card) = ∑ _i ∈ P, δ ^ P.card :=
        sum_congr rfl fun i hi => by rw [insert_eq_of_mem hi]
      rw [hx, hy, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring

/-- Markov's inequality retains at least a quarter of the unrestricted
weight of any prescription on at most two slots. -/
theorem expect_survival (h : P ⊆ U) (hp : P.card ≤ 2) (hU : (U.card : ℝ) ≤ q)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hrδ : δ ≤ 5*r/4) (hlarge : 8 ≤ r*q) :
    δ ^ P.card / 4 ≤
      avg U δ (fun R => if P ⊆ R ∧ (R.card : ℝ) ≤ 2*r*q then (1 : ℝ) else 0) := by
  have hq := (Nat.cast_nonneg (α := ℝ) U.card).trans hU
  have hsize : (P.card : ℝ) + ((U \ P).card : ℝ) * δ ≤ 3/2 * (r*q) := by
    have hs : ((U \ P).card : ℝ) ≤ q :=
      (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hU
    have hp' : (P.card : ℝ) ≤ 2 := by exact_mod_cast hp
    linarith only [hp', hlarge, mul_le_mul_of_nonneg_right hs hδ, mul_le_mul_of_nonneg_left hrδ hq]
  have hm : 2*r*q * avg U δ (fun R => if P ⊆ R then (1 : ℝ) else 0) ≤
      avg U δ (fun R => if P ⊆ R then (R.card : ℝ) else 0) +
      2*r*q * avg U δ (fun R => if P ⊆ R ∧ (R.card : ℝ) ≤ 2*r*q then (1 : ℝ) else 0) := by
    simp only [avg, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun R _ => ?_
    rw [mul_left_comm (2*r*q) (prob U δ R), mul_left_comm (2*r*q) (prob U δ R), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg U δ hδ hδ' R)
    by_cases hs : P ⊆ R
    · by_cases ht : (R.card : ℝ) ≤ 2*r*q
      · simp [hs, ht]
      · simpa [hs, ht] using (not_le.mp ht).le
    · simp [hs]
  rw [avg_subset_indicator h, avg_subset_size h] at hm
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < 2*r*q)).mp
  linear_combination hm + mul_le_mul_of_nonneg_right hsize (pow_nonneg hδ P.card)

/-- Summing the survival estimate over all pairs in a fixed set. -/
theorem expect_surviving_pairs (h : D ⊆ U) (hU : (U.card : ℝ) ≤ q)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hrδ : δ ≤ 5*r/4) (hlarge : 8 ≤ r*q) :
    δ^2 * ((D.card.choose 2 : ℕ) : ℝ) / 4 ≤
      avg U δ (fun R => if (R.card : ℝ) ≤ 2*r*q then (((D ∩ R).card.choose 2 : ℕ) : ℝ) else 0) := by
  have hc (R : Finset V) :
      (if (R.card : ℝ) ≤ 2*r*q then (((D ∩ R).card.choose 2 : ℕ) : ℝ) else 0) =
      ∑ P ∈ D.powersetCard 2, if P ⊆ R ∧ (R.card : ℝ) ≤ 2*r*q then (1 : ℝ) else 0 := by
    by_cases ht : (R.card : ℝ) ≤ 2*r*q
    · have he : (D.powersetCard 2).filter (· ⊆ R) = (D ∩ R).powersetCard 2 := by
        ext P
        simp only [mem_filter, mem_powersetCard, subset_inter_iff]
        tauto
      simp only [ht, if_true, and_true]
      rw [← sum_filter, he, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
    · simp [ht]
  simp_rw [avg, hc, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _P ∈ D.powersetCard 2, δ^2 / 4 := by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun P hP => ?_
      obtain ⟨hs, hk⟩ := mem_powersetCard.mp hP
      have hp := expect_survival (hs.trans h) hk.le hU hδ hδ' hrδ hlarge
      rw [hk] at hp
      exact hp

end Endpoint.Thinning
