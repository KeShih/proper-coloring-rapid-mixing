import Endpoint.Thinning

/-! # Expected counts of subsets retained by a mask -/

open Finset

namespace Endpoint.Thinning

variable {V : Type*} [DecidableEq V] {D U : Finset V}

/-- A prescribed set of slots is retained exactly when none is missed. -/
theorem avg_subset_indicator (h : D ⊆ U) (δ : ℝ) :
    avg U δ (fun R => if D ⊆ R then (1 : ℝ) else 0) = δ ^ D.card := by
  let g : V → ℝ := fun v => if v ∈ D then 0 else 1
  have hmiss (R : Finset V) :
      (if D ⊆ R then (1 : ℝ) else 0) = ∏ v ∈ U \ R, g v := by
    by_cases hr : D ⊆ R
    · rw [if_pos hr]
      exact (prod_eq_one fun v hv => if_neg (fun hd => (mem_sdiff.mp hv).2 (hr hd))).symm
    · rw [if_neg hr]
      obtain ⟨v, hv, hvr⟩ := not_subset.mp hr
      exact (prod_eq_zero (mem_sdiff.mpr ⟨h hv, hvr⟩) (if_pos hv : g v = 0)).symm
  calc
    _ = ∏ v ∈ U, (δ + (1 - δ) * g v) := by
      rw [avg, prod_add]
      apply sum_congr rfl
      intro R _
      rw [hmiss R, prob, prod_mul_distrib, prod_const, prod_const, mul_assoc]
    _ = δ ^ D.card := by
      rw [← prod_sdiff h]
      have he : ∏ v ∈ U \ D, (δ + (1 - δ) * g v) = 1 := by
        apply prod_eq_one
        intro v hv
        simp [g, (mem_sdiff.mp hv).2]
      rw [he, one_mul, ← prod_const]
      exact prod_congr rfl fun v hv => by simp [g, hv]

theorem expect_choose_card (h : D ⊆ U) (δ : ℝ) (k : ℕ) :
    avg U δ (fun R => (((D ∩ R).card.choose k : ℕ) : ℝ)) =
      δ ^ k * ((D.card.choose k : ℕ) : ℝ) := by
  have hc (R : Finset V) :
      (((D ∩ R).card.choose k : ℕ) : ℝ) =
        ∑ P ∈ D.powersetCard k, if P ⊆ R then (1 : ℝ) else 0 := by
    have he : (D.powersetCard k).filter (· ⊆ R) = (D ∩ R).powersetCard k := by
      ext P
      simp only [mem_filter, mem_powersetCard, subset_inter_iff]
      tauto
    rw [← sum_filter, he, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
  simp_rw [avg, hc, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _P ∈ D.powersetCard k, δ ^ k := by
      refine sum_congr rfl fun P hP => ?_
      obtain ⟨hs, hk⟩ := mem_powersetCard.mp hP
      exact (avg_subset_indicator (hs.trans h) δ).trans (congrArg (δ ^ ·) hk)
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

theorem expect_choose_two (h : D ⊆ U) (δ : ℝ) :
    avg U δ (fun R => (((D ∩ R).card.choose 2 : ℕ) : ℝ)) =
      δ ^ 2 * ((D.card.choose 2 : ℕ) : ℝ) :=
  expect_choose_card h δ 2

end Endpoint.Thinning
