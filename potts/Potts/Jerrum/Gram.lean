import Mathlib

/-! # Positive semidefinite min-matrices

`[min(a_i, a_j)]` is a Gram matrix (of the indicators of `[0, a_i]`) for
nonnegative `a`, hence positive semidefinite. We prove this by induction:
subtracting the minimum `m` gives `min(a_i, a_j) = m + min(a_i - m, a_j - m)`,
a nonnegative multiple of the all-ones matrix plus a min-matrix with a zero row.
The block version restricts to pairs with equal labels `r i = r j`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Potts.Jerrum

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

theorem sum_sum_mul_eq_sq (S : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, f i * f j = (∑ i ∈ S, f i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]

/-- The min-matrix of nonnegative numbers is positive semidefinite. -/
theorem minGram_nonneg (S : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) (f : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, min (a i) (a j) * f i * f j := by
  induction S using Finset.strongInduction generalizing a with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S a hS
    set m := a i₀
    set b : ι → ℝ := fun i => a i - m
    have hb : ∀ i ∈ S, 0 ≤ b i := fun i hi => sub_nonneg.mpr (hmin i hi)
    have hbi₀ : b i₀ = 0 := sub_self _
    have hsplit : ∀ i j, min (a i) (a j) * f i * f j =
        m * (f i * f j) + min (b i) (b j) * f i * f j := by
      intro i j
      have : min (a i) (a j) = m + min (b i) (b j) := by
        simp only [b]
        rw [min_sub_sub_right]
        ring
      rw [this]
      ring
    have hsum : ∑ i ∈ S, ∑ j ∈ S, min (a i) (a j) * f i * f j =
        m * (∑ i ∈ S, f i) ^ 2 + ∑ i ∈ S, ∑ j ∈ S, min (b i) (b j) * f i * f j := by
      rw [← sum_sum_mul_eq_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hsplit i j
    rw [hsum]
    have hrest : ∑ i ∈ S, ∑ j ∈ S, min (b i) (b j) * f i * f j =
        ∑ i ∈ S.erase i₀, ∑ j ∈ S.erase i₀, min (b i) (b j) * f i * f j := by
      rw [← Finset.sum_erase S (a := i₀)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_erase S (a := i₀)]
        rw [hbi₀, min_eq_right (hb i (Finset.mem_of_mem_erase hi))]
        ring
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [hbi₀, min_eq_left (hb j hj)]
        ring
    rw [hrest]
    refine add_nonneg (mul_nonneg (ha i₀ hi₀) (sq_nonneg _)) ?_
    exact ih (S.erase i₀) (Finset.erase_ssubset hi₀) b
      (fun i hi => hb i (Finset.mem_of_mem_erase hi))

/-- Splitting a double sum restricted to equal labels into blocks. -/
theorem sum_sum_block (S : Finset ι) (r : ι → κ) (F : ι → ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (if r i = r j then F i j else 0) =
      ∑ z ∈ S.image r, ∑ i ∈ S.filter (fun i => r i = z),
        ∑ j ∈ S.filter (fun j => r j = z), F i j := by
  have h1 : ∀ i ∈ S, ∑ j ∈ S, (if r i = r j then F i j else 0) =
      ∑ j ∈ S.filter (fun j => r j = r i), F i j := by
    intro i _
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by simp only [eq_comm]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := S.image r)
    (fun i hi => Finset.mem_image_of_mem r hi)]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Block min-matrices of nonnegative numbers are positive semidefinite. -/
theorem blockMinGram_nonneg (S : Finset ι) (r : ι → κ) (a : ι → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i)
    (f : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, (if r i = r j then min (a i) (a j) * f i * f j else 0) := by
  rw [sum_sum_block]
  exact Finset.sum_nonneg fun z _ =>
    minGram_nonneg _ a (fun i hi => ha i (Finset.mem_of_mem_filter i hi)) f

/-- Block rank-one forms `c(r i) u_i u_j` with `c ≥ 0` are positive semidefinite. -/
theorem blockRankOne_nonneg (S : Finset ι) (r : ι → κ) (c : κ → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c (r i)) (u : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, (if r i = r j then c (r i) * u i * u j else 0) := by
  rw [sum_sum_block]
  refine Finset.sum_nonneg fun z hz => ?_
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hz
  have h : ∀ i ∈ S.filter (fun i => r i = r i₀), ∑ j ∈ S.filter (fun j => r j = r i₀),
      c (r i) * u i * u j = c (r i₀) * (u i * ∑ j ∈ S.filter (fun j => r j = r i₀), u j) := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  exact mul_nonneg (hc i₀ hi₀) (sq_nonneg _)

end Potts.Jerrum
