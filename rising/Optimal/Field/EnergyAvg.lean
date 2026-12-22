import Optimal.Field.Energy

/-! # Averaging the additive energy over hard instances -/

open Finset ColoringFiveQuarters Potts

namespace Optimal.Field

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ)
  (A : V → Finset ℕ) (p : ℕ) {w : V → ℝ}

/-- Averaged energy at zero blank activity, expressed in terms of
prior-weighted active-site counts. -/
theorem dirichlet_additive_le (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hw : ∀ i, 0 < w i) (u : V → ℕ → ℝ) :
    4 * dirichlet G β 0 A p w (fun y => ∑ i, u i (y i)) ≤
      ∑ i, ∑ a ∈ A i, ∑ b ∈ A i, if a < b then
        activity G β A i a b * (u i a - u i b)^2 / w i else 0 := by
  let f (y : V → ℕ) := ∑ i, u i (y i)
  have hinst (F : Finset (Sym2 V) × Finset V) :
      4 * (prior G β 0 F *
        ∑ x ∈ inst A p F, f x * gen (hard F.1) (flagList A p F.2) w f x) ≤
        prior G β 0 F * (∑ i, ∑ a ∈ A i, ∑ b ∈ A i, if a < b then
          ((active (hard F.1) A i a b).card : ℝ) * (u i a - u i b)^2 / w i else 0) := by
    rcases F.2.eq_empty_or_nonempty with h | ⟨v,hv⟩
    · have he : flagList A p F.2 = A := by funext i; simp [flagList, h]
      unfold inst
      rw [he, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (gen_additive_le (hard F.1) A hw u)
        (prior_nonneg G β 0 hβ (by intro i; simp) F)
    · have hz : prior G β 0 F = 0 := by
        unfold prior
        rw [prod_eq_zero (mem_univ v) (by simp [hv]), mul_zero]
      simp [hz]
  rw [dirichlet, sum_mul_avgGen, mul_sum]
  refine (sum_le_sum fun F (_ : F ∈ flags G) => hinst F).trans_eq ?_
  simp only [mul_sum]
  refine sum_comm.trans (sum_congr rfl fun i _ => ?_)
  refine sum_comm.trans (sum_congr rfl fun a _ => ?_)
  refine sum_comm.trans (sum_congr rfl fun b _ => ?_)
  by_cases h : a < b
  · simp only [if_pos h, activity, sum_mul, sum_div, mul_div_assoc, mul_assoc]
  · simp [h]

end

end Optimal.Field
