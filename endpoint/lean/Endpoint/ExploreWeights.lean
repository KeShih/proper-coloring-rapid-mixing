import ColoringFiveQuarters.Defs

/-! # Weighted island sums for discovery and the exterior shadow -/

namespace Endpoint.Explore

open Finset Real

noncomputable section

variable {I Z : Type*} [DecidableEq I] [Fintype Z]

/-- The sum over supports containing a given row, charged at exponent u. -/
def hit (w : Z → ℝ) (rows : Z → Finset I) (u : ℝ) (i : I) : ℝ :=
  ∑ z with i ∈ rows z, w z * exp (u * (rows z).card)

private lemma extra (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

/-- Adding row costs at most A only requires the larger moment at
specified hits. This applies to the shadow with u = 0 and A = 1. -/
theorem row_increment (Y : Finset I) (w : Z → ℝ) (rows : Z → Finset I)
    (L : I → ℝ) (u A : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hY : ∀ z, rows z ⊆ Y)
    (hL : ∀ i ∈ Y, 0 ≤ L i) (hA : ∀ i ∈ Y, L i ≤ A) :
    ∑ z, w z * exp (u * (rows z).card) * (exp (∑ i ∈ rows z, L i) - 1)
      ≤ ∑ i ∈ Y, L i * hit w rows (u+A) i := by
  have hl (z : Z) : 0 ≤ ∑ i ∈ rows z, L i :=
    sum_nonneg fun i hi => hL i (hY z hi)
  have hu (z : Z) : ∑ i ∈ rows z, L i ≤ A * (rows z).card := by
    simpa [mul_comm] using sum_le_sum (s := rows z) (fun i hi => hA i (hY z hi))
  calc
    _ ≤ ∑ z, (∑ i ∈ rows z, L i) * (w z * exp ((u+A) * (rows z).card)) := by
      refine sum_le_sum fun z _ => ?_
      refine le_trans (mul_le_mul_of_nonneg_left (extra _)
        (mul_nonneg (hw z) (exp_pos _).le)) ?_
      rw [add_mul, exp_add]
      have he := exp_le_exp.mpr (hu z)
      have hp := mul_le_mul_of_nonneg_left he
        (mul_nonneg (hl z) (mul_nonneg (hw z) (exp_pos (u * (rows z).card)).le))
      convert hp using 1 <;> ring
    _ = _ := by
      simp only [hit, sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm (s := Y)]
      apply sum_congr rfl
      intro z _
      rw [sum_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hY z)]

/-- Unforced island cost in the direct stage. Only the average of the row
charges is multiplied by the larger constant. -/
theorem island_unforced (Y : Finset I) (w : Z → ℝ) (rows : Z → Finset I)
    (L : I → ℝ) (u A B M : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hY : ∀ z, rows z ⊆ Y)
    (hL : ∀ i ∈ Y, 0 ≤ L i) (hA : ∀ i ∈ Y, L i ≤ A)
    (hm : ∑ z, w z * exp (u * (rows z).card) ≤ B)
    (hh : ∀ i ∈ Y, hit w rows (u+A) i ≤ M) :
    ∑ z, w z * exp (u * (rows z).card + ∑ i ∈ rows z, L i)
      ≤ B + M * ∑ i ∈ Y, L i := by
  have he := row_increment Y w rows L u A hw hY hL hA
  have ht : ∑ i ∈ Y, L i * hit w rows (u+A) i ≤ M * ∑ i ∈ Y, L i := by
    rw [mul_comm, sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (hL i hi)
  simp only [exp_add, ← mul_assoc]
  simp only [mul_sub, mul_one, sum_sub_distrib] at he
  linarith

/-- For an island, N i is the set of other rows nonadjacent to i. -/
def shadow (N : I → Finset I) (V : Finset I) (i : I) : ℝ :=
  ∑ j ∈ V, if j ∈ N i ∧ (N i).card ≤ (N j).card then
      1 / ((N j).card + (1 : ℝ)) else 0

theorem shadow_nonneg (N : I → Finset I) (V : Finset I) (i : I) :
    0 ≤ shadow N V i :=
  sum_nonneg fun _ _ => by split <;> positivity

private theorem degree_charge (N V : Finset I) (c : I → ℝ)
    (hc : ∀ i ∈ V, c i ≤ if i ∈ N then 1 / (N.card + (1:ℝ)) else 0) :
    ∑ i ∈ V, c i ≤ 1 := by
  refine le_trans (sum_le_sum hc) ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  have hh := card_le_card (show V.filter (· ∈ N) ⊆ N from fun i hi => (mem_filter.mp hi).2)
  exact le_trans (Nat.cast_le.mpr hh) (by simp)

theorem shadow_le_one (N : I → Finset I) (V : Finset I) (i : I) :
    shadow N V i ≤ 1 := by
  refine degree_charge (N i) V _ fun j _ => ?_
  split
  · rename_i h
    rw [if_pos h.1]
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h.2) _)
  · split <;> positivity

theorem shadow_total (N : I → Finset I) (Y V : Finset I)
    (hN : ∀ i j, j ∈ N i → i ∈ N j) :
    ∑ i ∈ Y, shadow N V i ≤ V.card := by
  unfold shadow
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ V, (1:ℝ) := by
      refine sum_le_sum fun j _ => degree_charge (N j) Y _ fun i _ => ?_
      split
      · rename_i h
        rw [if_pos (hN i j h.1)]
      · split <;> positivity
    _ = _ := by simp

/-- The exponential excess of an exterior island is proportional to the
number of tested positions, even when one color occurs at many rows. -/
theorem shadow_exp (N : I → Finset I) (Y V : Finset I)
    (hN : ∀ i j, j ∈ N i → i ∈ N j)
    (w : Z → ℝ) (rows : Z → Finset I) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ z, 0 ≤ w z) (hY : ∀ z, rows z ⊆ Y)
    (hh : ∀ i ∈ Y, hit w rows 1 i ≤ M) :
    ∑ z, w z * (exp (∑ i ∈ rows z, shadow N V i) - 1) ≤ M * V.card := by
  have he := row_increment Y w rows (shadow N V) 0 1 hw hY
    (fun i _ => shadow_nonneg N V i) (fun i _ => shadow_le_one N V i)
  simp only [zero_mul, exp_zero, mul_one, zero_add] at he
  refine he.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shadow_total N Y V hN) hM)
  rw [mul_comm, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hh i hi) (shadow_nonneg N V i)

theorem singleton_exp {S : Type*} (H : Finset S) (h : S → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (h₀ : ∀ s ∈ H, 0 ≤ h s) (h₂ : ∀ s ∈ H, h s ≤ 2) :
    ∑ s ∈ H, (2 * C) * (exp (h s) - 1) ≤ (2 * C * exp 2) * ∑ s ∈ H, h s := by
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_assoc (2 * C), mul_comm (exp 2)]
  exact mul_le_mul_of_nonneg_left ((extra _).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h₂ s hs)) (h₀ s hs))) (by positivity)

/-- A required row can use the full enlarged hit moment. -/
theorem island_forced (Y : Finset I) (w : Z → ℝ) (rows : Z → Finset I)
    (L : I → ℝ) (u A : ℝ) (i : I)
    (hw : ∀ z, 0 ≤ w z) (hY : ∀ z, rows z ⊆ Y)
    (hA : ∀ i ∈ Y, L i ≤ A) :
    ∑ z with i ∈ rows z, w z * exp (u * (rows z).card + ∑ j ∈ rows z, L j) ≤
      hit w rows (u+A) i := by
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hw z)
  rw [add_mul]
  apply add_le_add_right
  simpa [mul_comm] using sum_le_sum (s := rows z) (fun j hj => hA j (hY z hj))

end

end Endpoint.Explore
