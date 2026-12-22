import Endpoint.HistoryCovTree

/-! # Summing cutoff errors over both orientations of a symmetric relation -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.History.Frame

private lemma reverse_cutoff_sum {X : Type*} (s : Finset X) (T : X → Finset X)
    (hsub : ∀ x ∈ s, T x ⊆ s) (hsymm : ∀ x y, y ∈ T x → x ∈ T y)
    (g : X → X → ℝ) :
    (∑ x ∈ s, ∑ y ∈ T x, g x y) = ∑ x ∈ s, ∑ y ∈ T x, g y x := by
  have pad (x : X) (hx : x ∈ s) (f : X → ℝ) :
      (∑ y ∈ T x, f y) = ∑ y ∈ s, if y ∈ T x then f y else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub x hx)]
  rw [sum_congr rfl (fun x hx => pad x hx (g x)), sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [pad x hx (fun y => g y x)]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : x ∈ T y
  · simp [h, hsymm y x h]
  · have h' : y ∉ T x := fun h' => h (hsymm x y h')
    simp [h, h']

/-- A row bound on the symmetric charges controls the averaged cutoff error.
The zero-charge terms vanish under the totalized division on real numbers. -/
theorem symmetric_cutoff {X : Type*} (s : Finset X) (T : X → Finset X)
    (k : X → X → ℝ) (H φ : X → ℝ) {q K : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ x ∈ s, 0 ≤ φ x) (hsub : ∀ x ∈ s, T x ⊆ s)
    (hsymm : ∀ x y, y ∈ T x → x ∈ T y) (hk : ∀ x y, 0 ≤ k x y)
    (hks : ∀ x y, k x y = k y x) (hb : ∀ x ∈ s, ∑ y ∈ T x, k x y ≤ q^2)
    (hΔ : ∀ x ∈ s, ∀ y ∈ T x, (H y - H x)^2 ≤ K * (φ x + φ y) * k x y ^ 2 / q ^ 2) :
    finE s (fun x => ∑ y ∈ T x, (H y-H x)^2 / k x y) ≤ 2 * K * finE s φ := by
  let g := fun x y => K * φ x * k x y / q ^ 2
  have edge (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ T x) :
      (H y - H x)^2 / k x y ≤ g x y + g y x := by
    unfold g
    rw [hks y x]
    rcases (hk x y).eq_or_lt with h|h
    · simp [← h]
    apply (div_le_iff₀ h).mpr
    exact (hΔ x hx y hy).trans_eq (by ring)
  have row (x : X) (hx : x ∈ s) : ∑ y ∈ T x, g x y ≤ K * φ x := by
    have hpos := mul_nonneg hK (hφ x hx)
    unfold g
    rw [← sum_div, ← mul_sum]
    rcases (sq_nonneg q).eq_or_lt with h|h
    · rw [← h, div_zero]
      exact hpos
    exact (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left (hb x hx) hpos)
  unfold finE
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum fun x hx => sum_le_sum (edge x hx)) ?_
  simp only [sum_add_distrib]
  rw [← reverse_cutoff_sum s T hsub hsymm g, ← two_mul, mul_assoc, mul_sum s φ K]
  exact mul_le_mul_of_nonneg_left (sum_le_sum row) (by norm_num)

end Endpoint.History.Frame
