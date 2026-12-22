import Optimal.Field.Defs
import Optimal.Field.Kernel

/-! # From active trees to the cost at a single site -/

open Finset ColoringFiveQuarters Potts Potts.Sampling

noncomputable section
namespace Optimal.Field

/-- The activity bound contributes a factor of two, canceled by the
restriction to unordered color pairs. -/
theorem pair_cost (A : Finset ℕ) (p h u : ℕ → ℝ) (d : ℕ → ℕ → ℝ)
    {r w : ℝ} (hr : 0 < r) (hw : 0 < w) (he : w = r * ∑ a ∈ A, h a)
    (hp : ∀ a ∈ A, 0 ≤ p a) (hh : ∀ a ∈ A, 0 < h a)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a < b → d a b ≤ 2 * min (p a * h b) (p b * h a)) :
    (∑ a ∈ A, ∑ b ∈ A, if a < b then d a b * (u a - u b)^2 / w else 0) ≤
      2 * ((∑ a ∈ A, p a * u a ^ 2) / r) := by
  let D := fun a b => if a < b then d a b * (u a - u b)^2 / w else 0
  let K := fun a b => min (p a * h b) (p b * h a) * (u a - u b)^2
  have hle (a) (ha : a ∈ A) (b) (hb : b ∈ A) :
      D a b + D b a ≤ 2 * (K a b / w) := by
    have ht (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hij : i < j) :
        D i j ≤ 2 * (K i j / w) := by
      unfold D K
      rw [if_pos hij, ← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hd i hi j hj hij) (sq_nonneg _)) hw.le
    rcases lt_trichotomy a b with h | rfl | h
    · rw [show D b a = 0 by simp [D, h.not_gt], add_zero]
      exact ht a ha b hb h
    · simp [D, K]
    · rw [show D a b = 0 by simp [D, h.not_gt], zero_add,
        show K a b = K b a by unfold K; rw [min_comm, sub_sq_comm]]
      exact ht b hb a ha h
  have hsum := sum_le_sum (s := A) fun a ha => sum_le_sum (s := A) (hle a ha)
  simp only [sum_add_distrib, ← mul_sum, ← sum_div] at hsum
  have heq : (∑ a ∈ A, ∑ b ∈ A, D b a) = ∑ a ∈ A, ∑ b ∈ A, D a b := sum_comm
  rw [heq, ← two_mul] at hsum
  refine (le_of_mul_le_mul_left hsum (by norm_num : (0 : ℝ) < 2)).trans ?_
  rw [div_le_iff₀ hw, he, show 2 * ((∑ a ∈ A, p a * u a ^ 2) / r) *
    (r * ∑ a ∈ A, h a) = 2 * (∑ a ∈ A, h a) * (∑ a ∈ A, p a * u a ^ 2) by
      field_simp]
  exact min_kernel A p h u hp hh

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {β : Sym2 V → ℝ} {A : V → Finset ℕ} {q : ℕ}

theorem marg_moment (hi : ∀ x ∈ supp G β 0 A q, ∀ i, x i ∈ A i)
    (i : V) (u : ℕ → ℝ) (r : ℝ) :
    (∑ a ∈ A i, marg G β A q i a * u a ^ 2) / r =
      ∑ x ∈ supp G β 0 A q, weight G β 0 A q x * (u (x i) ^ 2 / r) := by
  simp only [← mul_div_assoc, ← sum_div]
  congr 1
  have hm : ∀ x ∈ supp G β 0 A q, x i ∈ A i := fun x hx => hi x hx i
  rw [← sum_fiberwise_of_maps_to hm (fun x => weight G β 0 A q x * u (x i) ^ 2)]
  refine sum_congr rfl fun a ha => ?_
  rw [marg, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

end Optimal.Field
