import Endpoint.TruePin

/-! # The set of sites observed in a random order without replacement -/

open Finset ColoringFiveQuarters

namespace Endpoint.PinLaw
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distribution of the unordered set of the first k observed sites. -/
def draw (H : Finset V) (k : ℕ) (S : Finset V) : ℝ :=
  match k with
  | 0 => if S = ∅ then 1 else 0
  | n+1 => finE H fun i =>
      ∑ U : Finset V, if S = insert i U then draw (H.erase i) n U else 0

theorem draw_zero (H S : Finset V) : draw H 0 S = if S = ∅ then 1 else 0 := by
  rw [draw]

theorem draw_nonneg (H : Finset V) (k : ℕ) (S : Finset V) : 0 ≤ draw H k S := by
  induction k generalizing H S with
  | zero =>
    rw [draw_zero]
    split <;> norm_num
  | succ k ih =>
    rw [draw]
    exact finE_nonneg _ fun i _ =>
      sum_nonneg fun U _ => ite_nonneg (ih (H.erase i) U) le_rfl

theorem draw_support {H S : Finset V} {k : ℕ} (h : draw H k S ≠ 0) :
    S ⊆ H ∧ S.card = k := by
  induction k generalizing H S with
  | zero =>
    have hh : S = ∅ := by
      by_contra he
      exact h (by rw [draw_zero, if_neg he])
    simp [hh]
  | succ k ih =>
    by_contra hs
    apply h
    rw [draw, finE, sum_eq_zero, zero_div]
    intro i hi
    apply sum_eq_zero
    intro U _
    split
    · rename_i he
      by_contra hu
      obtain ⟨hu', hk⟩ := ih hu
      have hni : i ∉ U := fun hmem => (mem_erase.mp (hu' hmem)).1 rfl
      exact hs (he.symm ▸ (show insert i U ⊆ H ∧ (insert i U).card = k + 1 from
        ⟨insert_subset hi (hu'.trans (erase_subset i H)), by rw [card_insert_of_notMem hni, hk]⟩))
    · rfl

/-- Separate the first observation in any test of the terminal set. -/
theorem draw_step (H : Finset V) (k : ℕ) (g : Finset V → ℝ) :
    ∑ S, draw H (k+1) S * g S =
      finE H (fun i => ∑ S, draw (H.erase i) k S * g (insert i S)) := by
  simp only [draw, finE, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun U _ => by simp [ite_mul]

theorem draw_sum (H : Finset V) (k : ℕ) (hk : k ≤ H.card) :
    ∑ S, draw H k S = 1 := by
  induction k generalizing H with
  | zero => simp [draw_zero]
  | succ k ih =>
    have hn : H.Nonempty := card_pos.mp (by omega)
    have hs := draw_step H k (fun _ => 1)
    simp only [mul_one] at hs
    rw [hs, ← finE_const H hn 1]
    refine finE_congr _ fun i hi => ih (H.erase i) ?_
    rw [card_erase_of_mem hi]
    omega

end
end Endpoint.PinLaw
