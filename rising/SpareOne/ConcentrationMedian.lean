import ColoringFiveQuarters.Consequences
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! # The median of a strict majority of accurate estimates -/

open Finset

namespace SpareOne

/-- The middle order statistic, counting repeated estimates separately. -/
noncomputable def median {r : ℕ} (y : Fin (2*r+1) → ℝ) : ℝ :=
  y (Tuple.sort y ⟨r, by omega⟩)

/-- A strict majority in a closed error interval keeps the median in that interval. -/
theorem median_good {r : ℕ} (y : Fin (2*r+1) → ℝ) (z t : ℝ)
    (h : r < (Finset.univ.filter fun i => |y i - z| ≤ t).card) :
    |median y - z| ≤ t := by
  let k : Fin (2*r+1) := ⟨r, by omega⟩
  let s := univ.filter fun i => |y i - z| ≤ t
  let p := Tuple.sort y
  have hcard : r < (s.image p.symm).card := by
    rw [card_image_of_injective _ p.symm.injective]
    exact h
  have hs (i) (hi : i ∈ s.image p.symm) : -t ≤ y (p i) - z ∧ y (p i) - z ≤ t := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [p.apply_symm_apply]
    exact abs_le.mp (mem_filter.mp hj).2
  have hmono : Monotone (y ∘ p) := Tuple.monotone_sort y
  change |y (p k) - z| ≤ t
  refine abs_le.mpr ⟨?_, ?_⟩
  · by_contra! hbad
    have hsub : s.image p.symm ⊆ Ioi k := by
      intro i hi
      apply mem_Ioi.mpr
      by_contra! hk
      exact hbad.not_ge ((hs i hi).1.trans (sub_le_sub (hmono hk) (le_refl z)))
    have hc := hcard.trans_le (card_le_card hsub)
    rw [Fin.card_Ioi] at hc
    simp only [k] at hc
    omega
  · by_contra! hbad
    have hsub : s.image p.symm ⊆ Iio k := by
      intro i hi
      apply mem_Iio.mpr
      by_contra! hk
      exact hbad.not_ge ((sub_le_sub (hmono hk) (le_refl z)).trans (hs i hi).2)
    have hc := hcard.trans_le (card_le_card hsub)
    rw [Fin.card_Iio] at hc
    exact (lt_irrefl r) hc

end SpareOne
