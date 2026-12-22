import Potts.Toggle.Walsh
import Potts.Probe

/-! # Scalar inequalities for one Walsh mode of the toggle

For a mode `R` of the unaffected trees write `ρ = 1 / mmin w R`; the empty
mode has `ρ = 0` (Lean's `1 / 0 = 0` plays the role of `1/∞`). Adding a tree
`X` of mass `s` changes the inverse minimum to `max (1/s) ρ`, and `X` wins the
enlarged mode iff `ρ ≤ 1/s`. The two scalar inequalities below are the
per-mode estimates of FLAGS.md §2: `drop_core` for a tree that disappears
(cycle, or one active and one frozen endpoint component) and `merge_core` for
two active trees `X`, `Y` merged by the new edge. No genericity is used: ties
only enlarge the old currents.
-/

open Finset

namespace Potts.Toggle

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Minimum masses after adding one tree -/

theorem mmin_pos {w : V → ℝ} {S : Finset (Finset V)} (hS : S.Nonempty)
    (hpos : ∀ D ∈ S, 0 < mass w D) : 0 < mmin w S := by
  rw [mmin, dif_pos hS]
  exact (lt_inf'_iff hS).mpr hpos

theorem inv_mmin_nonneg {w : V → ℝ} {S : Finset (Finset V)}
    (hpos : ∀ D ∈ S, 0 < mass w D) : 0 ≤ 1 / mmin w S := by
  by_cases hS : S.Nonempty
  · exact le_of_lt (one_div_pos.mpr (mmin_pos hS hpos))
  · rw [not_nonempty_iff_eq_empty] at hS
    simp [hS, mmin]

theorem inv_mmin_insert {w : V → ℝ} {X : Finset V} {S : Finset (Finset V)}
    (hX : 0 < mass w X) (hpos : ∀ D ∈ S, 0 < mass w D) :
    1 / mmin w (insert X S) = max (1 / mass w X) (1 / mmin w S) := by
  by_cases hS : S.Nonempty
  · have hm := mmin_pos hS hpos
    have e : mmin w (insert X S) = min (mass w X) (mmin w S) := by
      rw [mmin, dif_pos (insert_nonempty X S), inf'_insert (H := hS), mmin, dif_pos hS]
    rw [e]
    rcases le_total (mass w X) (mmin w S) with h | h
    · rw [min_eq_left h, max_eq_left (one_div_le_one_div_of_le hX h)]
    · rw [min_eq_right h, max_eq_right (one_div_le_one_div_of_le hm h)]
  · rw [not_nonempty_iff_eq_empty] at hS
    subst hS
    have e : mmin w (insert X (∅ : Finset (Finset V))) = mass w X := by
      rw [mmin, dif_pos (insert_nonempty X ∅)]
      simp
    rw [e]
    have e0 : mmin w (∅ : Finset (Finset V)) = 0 := by simp [mmin]
    rw [e0, div_zero]
    exact (max_eq_left (le_of_lt (one_div_pos.mpr hX))).symm

theorem wins_insert_iff {w : V → ℝ} {X : Finset V} {S : Finset (Finset V)}
    (hX : 0 < mass w X) (hpos : ∀ D ∈ S, 0 < mass w D) :
    Wins w (insert X S) X ↔ 1 / mmin w S ≤ 1 / mass w X := by
  unfold Wins
  simp only [mem_insert_self, true_and, forall_mem_insert, le_refl]
  by_cases hS : S.Nonempty
  · have hm := mmin_pos hS hpos
    rw [one_div_le_one_div hm hX, mmin, dif_pos hS, le_inf'_iff]
  · rw [not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, true_iff]
    have e0 : mmin w (∅ : Finset (Finset V)) = 0 := by simp [mmin]
    rw [e0, div_zero]
    exact le_of_lt (one_div_pos.mpr hX)

/-! ### Scalar cores -/

/-- A tree `X` of mass `s` that is lost: the discrepancy of its mode is paid by
its old current. -/
theorem drop_core (s ρ b : ℝ) (hs : 0 < s) (hρ : 0 ≤ ρ) :
    (b * max (1 / s) ρ - b * ρ) ^ 2 ≤ if ρ ≤ 1 / s then b ^ 2 / s ^ 2 else 0 := by
  have hp : 0 < 1 / s := one_div_pos.mpr hs
  split_ifs with h
  · rw [max_eq_left h]
    have e : b ^ 2 / s ^ 2 = b ^ 2 * (1 / s) ^ 2 := by rw [div_pow, one_pow]; ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg b) (mul_nonneg hρ (by linarith : 0 ≤ 2 * (1 / s) - ρ))]
  · rw [max_eq_right (le_of_lt (not_le.mp h))]
    simp

/-- The constant-part discrepancy of the merge. -/
theorem merge_const_core (s t ρ d : ℝ) (hs : 0 < s) (ht : 0 < t) (hρ : 0 ≤ ρ) :
    (d * max (1 / s) (max (1 / t) ρ) - d * ρ) ^ 2 ≤
      (if max (1 / t) ρ ≤ 1 / s then d ^ 2 / s ^ 2 else 0) +
        (if max (1 / s) ρ ≤ 1 / t then d ^ 2 / t ^ 2 else 0) := by
  have hp : 0 < 1 / s := one_div_pos.mpr hs
  have hq : 0 < 1 / t := one_div_pos.mpr ht
  have nn1 : 0 ≤ (if max (1 / t) ρ ≤ 1 / s then d ^ 2 / s ^ 2 else 0) := by
    split_ifs <;> positivity
  have nn2 : 0 ≤ (if max (1 / s) ρ ≤ 1 / t then d ^ 2 / t ^ 2 else 0) := by
    split_ifs <;> positivity
  by_cases h1 : max (1 / t) ρ ≤ 1 / s
  · rw [max_eq_left h1, if_pos h1]
    have hρs : ρ ≤ 1 / s := le_trans (le_max_right _ _) h1
    have e : d ^ 2 / s ^ 2 = d ^ 2 * (1 / s) ^ 2 := by rw [div_pow, one_pow]; ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg d) (mul_nonneg hρ (by linarith : 0 ≤ 2 * (1 / s) - ρ))]
  · by_cases h2 : max (1 / s) ρ ≤ 1 / t
    · rw [if_pos h2]
      have hρt : ρ ≤ 1 / t := le_trans (le_max_right _ _) h2
      have hst : 1 / s ≤ 1 / t := le_trans (le_max_left _ _) h2
      have e1 : max (1 / s) (max (1 / t) ρ) = 1 / t := by
        rw [max_eq_left hρt, max_eq_right hst]
      rw [e1]
      have e : d ^ 2 / t ^ 2 = d ^ 2 * (1 / t) ^ 2 := by rw [div_pow, one_pow]; ring
      rw [e]
      nlinarith [mul_nonneg (sq_nonneg d) (mul_nonneg hρ (by linarith : 0 ≤ 2 * (1 / t) - ρ))]
    · have hρs : 1 / s < ρ ∧ 1 / t < ρ := by
        simp only [max_le_iff, not_and_or, not_le] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> constructor <;> linarith
      obtain ⟨hρs, hρt⟩ := hρs
      have e0 : d * max (1 / s) (max (1 / t) ρ) - d * ρ = 0 := by
        rw [max_eq_right (le_of_lt hρt), max_eq_right (le_of_lt hρs), sub_self]
      rw [e0, zero_pow two_ne_zero]
      linarith

/-- The linear-part discrepancy of the merge together with the new current of the
merged tree, against the old single-tree currents. -/
theorem merge_lin_core (s t ρ b c : ℝ) (hs : 0 < s) (ht : 0 < t) (hρ : 0 ≤ ρ) :
    (b * max (1 / s) ρ - b * max (1 / (s + t)) ρ +
        (c * max (1 / t) ρ - c * max (1 / (s + t)) ρ)) ^ 2 +
      (if ρ ≤ 1 / (s + t) then (b + c) ^ 2 / (s + t) ^ 2 else 0) ≤
    (if ρ ≤ 1 / s then b ^ 2 / s ^ 2 else 0) + (if ρ ≤ 1 / t then c ^ 2 / t ^ 2 else 0) := by
  have hst : 0 < s + t := add_pos hs ht
  have hms : 1 / (s + t) < 1 / s := one_div_lt_one_div_of_lt hs (by linarith)
  have hmt : 1 / (s + t) < 1 / t := one_div_lt_one_div_of_lt ht (by linarith)
  have nnb : 0 ≤ (if ρ ≤ 1 / s then b ^ 2 / s ^ 2 else 0) := by split_ifs <;> positivity
  have nnc : 0 ≤ (if ρ ≤ 1 / t then c ^ 2 / t ^ 2 else 0) := by split_ifs <;> positivity
  by_cases hm : ρ ≤ 1 / (s + t)
  · have hρs : ρ ≤ 1 / s := le_trans hm (le_of_lt hms)
    have hρt : ρ ≤ 1 / t := le_trans hm (le_of_lt hmt)
    rw [if_pos hm, if_pos hρs, if_pos hρt, max_eq_left hρs, max_eq_left hρt, max_eq_left hm]
    have key := Potts.Probe.merge_retention s t (b / s) (c / t) hs ht
    simp only at key
    have hs0 : s ≠ 0 := ne_of_gt hs
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hst0 : s + t ≠ 0 := ne_of_gt hst
    have e1 : b * (1 / s) - b * (1 / (s + t)) + (c * (1 / t) - c * (1 / (s + t))) =
        b / s + c / t - (s * (b / s) + t * (c / t)) / (s + t) := by
      field_simp
      ring
    have e2 : (b + c) ^ 2 / (s + t) ^ 2 = ((s * (b / s) + t * (c / t)) / (s + t)) ^ 2 := by
      field_simp
    have e3 : b ^ 2 / s ^ 2 = (b / s) ^ 2 := by rw [div_pow]
    have e4 : c ^ 2 / t ^ 2 = (c / t) ^ 2 := by rw [div_pow]
    rw [e1, e2, e3, e4]
    exact key
  · rw [if_neg hm]
    have hm' : 1 / (s + t) < ρ := not_le.mp hm
    rw [max_eq_right (le_of_lt hm')]
    by_cases hρs : ρ ≤ 1 / s
    · by_cases hρt : ρ ≤ 1 / t
      · -- both old trees win; the merged one loses
        rw [if_pos hρs, if_pos hρt, max_eq_left hρs, max_eq_left hρt]
        have hα : 0 ≤ 1 - ρ * s := by
          have := mul_le_mul_of_nonneg_right hρs (le_of_lt hs)
          rw [one_div_mul_cancel (ne_of_gt hs)] at this
          linarith
        have hβ : 0 ≤ 1 - ρ * t := by
          have := mul_le_mul_of_nonneg_right hρt (le_of_lt ht)
          rw [one_div_mul_cancel (ne_of_gt ht)] at this
          linarith
        have hsum : (1 - ρ * s) + (1 - ρ * t) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hm') (le_of_lt hst)
          rw [one_div_mul_cancel (ne_of_gt hst)] at this
          nlinarith
        have key := Potts.Probe.intermediate_bound (1 - ρ * s) (1 - ρ * t) (b / s) (c / t)
          hα hβ hsum
        have e1 : b * (1 / s) - b * ρ + (c * (1 / t) - c * ρ) =
            (1 - ρ * s) * (b / s) + (1 - ρ * t) * (c / t) := by
          field_simp
        rw [e1, ← div_pow, ← div_pow, add_zero]
        exact key
      · rw [if_pos hρs, if_neg hρt, max_eq_left hρs, max_eq_right (le_of_lt (not_le.mp hρt))]
        simp only [sub_self, add_zero]
        have e : b ^ 2 / s ^ 2 = b ^ 2 * (1 / s) ^ 2 := by rw [div_pow, one_pow]; ring
        rw [e]
        nlinarith [mul_nonneg (sq_nonneg b) (mul_nonneg hρ (by linarith : 0 ≤ 2 * (1 / s) - ρ))]
    · rw [if_neg hρs, max_eq_right (le_of_lt (not_le.mp hρs))]
      by_cases hρt : ρ ≤ 1 / t
      · rw [if_pos hρt, max_eq_left hρt]
        simp only [sub_self, zero_add]
        have e : c ^ 2 / t ^ 2 = c ^ 2 * (1 / t) ^ 2 := by rw [div_pow, one_pow]; ring
        rw [e]
        nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg hρ (by linarith : 0 ≤ 2 * (1 / t) - ρ))]
      · rw [if_neg hρt, max_eq_right (le_of_lt (not_le.mp hρt))]
        simp

end

end Potts.Toggle
