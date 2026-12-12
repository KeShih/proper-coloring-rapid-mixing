import SpareOne.TapeBatchSplit

/-! # Pushforward of independent uniform random inputs through a product of maps -/

open Finset
open scoped Classical
namespace SpareOne

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq α]

/-- A fiber of a coordinatewise map is the product of the corresponding fibers. -/
theorem joint_fiber (X : ι → β → α) (y : ι → α) :
    (((univ.filter fun v : ι → β => (fun i => X i (v i)) = y).card : ℝ) /
      (Fintype.card β : ℝ) ^ Fintype.card ι) =
    ∏ i, (((univ.filter fun b : β => X i b = y i).card : ℝ) / (Fintype.card β : ℝ)) := by
  have hf : (univ.filter fun v : ι → β => (fun i => X i (v i)) = y) =
      Fintype.piFinset (fun i => univ.filter fun b : β => X i b = y i) := by
    ext v
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hf, Fintype.card_piFinset, Nat.cast_prod, prod_div_distrib, prod_const, card_univ]

/-- A tuple of independently generated outputs has the product law,
without any positivity requirement on the sizes of the fibers. -/
theorem joint_pushforward (A : ι → Finset α) (p : ι → α → ℝ) (X : ι → β → α)
    (hX : ∀ i b, X i b ∈ A i)
    (hlaw : ∀ i, ∀ y ∈ A i,
      (((univ.filter fun b => X i b = y).card : ℝ) / (Fintype.card β : ℝ)) = p i y)
    (E : (ι → α) → Prop) :
    (∑ v : ι → β, if E (fun i => X i (v i)) then (1 : ℝ) else 0) /
      (Fintype.card β : ℝ) ^ Fintype.card ι =
      ∑ y ∈ Fintype.piFinset A, if E y then ∏ i, p i (y i) else 0 := by
  let Y (v : ι → β) := fun i => X i (v i)
  let F (y : ι → α) := if E y then (1 : ℝ) else 0
  have hy (v : ι → β) : Y v ∈ Fintype.piFinset A :=
    Fintype.mem_piFinset.mpr (fun i => hX _ _)
  have hs (v : ι → β) : F (Y v) =
      ∑ y ∈ Fintype.piFinset A, if Y v = y then F y else 0 := by
    rw [sum_ite_eq, if_pos (hy v)]
  change (∑ v, F (Y v)) / _ = _
  rw [sum_congr rfl (fun v _ => hs v), sum_comm, sum_div]
  refine sum_congr rfl fun y hmem => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h : E y
  · rw [show F y = 1 by simp [F, h], mul_one, if_pos h, joint_fiber X y]
    exact prod_congr rfl fun i _ => hlaw i _ (Fintype.mem_piFinset.mp hmem i)
  · simp [F, h]

end SpareOne
