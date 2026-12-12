import Endpoint.PaletteWeightsFixed

/-! # Multiplicative sensitivity of the boundary solution

A positive maximum of the difference must occur at a changed coordinate.
Taking the coordinates one by one yields the factor two in the exponent
without differentiating the maximum or dividing by any weight.
-/

open Finset
open scoped Classical
namespace Endpoint.PaletteFloor.IsAggregator
noncomputable section

variable {I V : Type*} [Fintype I] {F : (V → ℝ) → (I → ℝ) → I → ℝ} {c : ℝ}
  {b b' : V → ℝ} {a a' : I → ℝ} {t : ℝ}

variable (h : IsAggregator F c)
include h

private theorem max_changed (ht : 0 ≤ t) (hb : ∀ v, b v ≤ t * b' v)
    (j : I) (hj : t * islandVector F b' a' j < islandVector F b a j) :
    ∃ i, a i ≠ a' i ∧ 0 < islandVector F b a i - t * islandVector F b' a' i ∧
      ∀ k, islandVector F b a k ≤ t * islandVector F b' a' k +
        (islandVector F b a i - t * islandVector F b' a' i) := by
  let x := islandVector F b a
  let y := islandVector F b' a'
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun k => x k - t * y k) ⟨j, mem_univ _⟩
  have hd : 0 < x i - t * y i := (sub_pos.mpr hj).trans_le (hi j (mem_univ j))
  have hu (k) : x k ≤ t * y k + (x i - t * y i) := by
    linarith only [hi k (mem_univ k)]
  refine ⟨i, ?_, hd, hu⟩
  intro he
  have hw := h.step_bound ht hd.le hb hu i he
  rw [show weightedStep F b a x = x from h.fixed b a,
    show weightedStep F b' a' y = y from h.fixed b' a'] at hw
  linarith only [hw, hd]

theorem compare_at_changes (ht : 0 ≤ t) (hb : ∀ v, b v ≤ t * b' v)
    (ha : ∀ i, a i ≠ a' i → islandVector F b a i ≤ t * islandVector F b' a' i)
    (j : I) :
    islandVector F b a j ≤ t * islandVector F b' a' j := by
  by_contra! hj
  obtain ⟨i, hi, hd, _⟩ := h.max_changed ht hb j hj
  exact (ha i hi).not_gt (sub_pos.mp hd)

theorem one_change (hb : ∀ v, 0 ≤ b v) (i : I) (ha : ∀ j, j ≠ i → a j = a' j)
    (j : I) :
    islandVector F b a j ≤ Real.exp (2 * |a i - a' i|) * islandVector F b a' j := by
  let x := islandVector F b a
  let y := islandVector F b a'
  let r := Real.exp |a i - a' i|
  have hr : 1 ≤ Real.exp (2 * |a i - a' i|) := Real.one_le_exp (by positivity)
  apply h.compare_at_changes (zero_le_one.trans hr)
    (fun v => le_mul_of_one_le_left (hb v) hr) _ j
  intro k hk
  obtain rfl : k = i := by by_contra hn; exact hk (ha k hn)
  rcases le_or_gt (x k) (y k) with hxy | hxy
  · exact hxy.trans (le_mul_of_one_le_left (h.value_nonneg b a' k) hr)
  obtain ⟨m, hm, hd, hu⟩ := h.max_changed (a := a) (a' := a') zero_le_one
    (fun v => (one_mul (b v)).symm.le) k (by simpa using hxy)
  obtain rfl : m = k := by by_contra hn; exact hm (ha m hn)
  simp only [one_mul] at hd hu
  have hc : F b x m ≤ F b y m + (x m - y m) / 2 := by
    simpa only [one_mul] using h.compare b b x y 1 (x m - y m) zero_le_one hd.le
      (fun v => (one_mul (b v)).symm.le) (fun v => by simpa only [one_mul] using hu v) m
  have hx : x m ≤ r * y m + (x m - y m) / 2 := calc
    x m = attenuate (a m) * F b x m := h.value b a m
    _ ≤ attenuate (a m) * (F b y m + (x m - y m) / 2) :=
      mul_le_mul_of_nonneg_left hc (attenuate_pos _).le
    _ ≤ r * attenuate (a' m) * F b y m + (x m - y m) / 2 := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (attenuate_change _ _) (h.nonneg _ _ _))
        (mul_le_of_le_one_left (by positivity) (attenuate_le _))
    _ = r * y m + (x m - y m) / 2 := by
      rw [mul_assoc, ← show y m = attenuate (a' m) * F b y m from h.value b a' m]
  rw [two_mul, Real.exp_add]
  change x m ≤ (r * r) * y m
  have hpos : 0 ≤ y m := h.value_nonneg _ _ _
  linarith only [hx, mul_nonneg (sq_nonneg (r - 1)) hpos]

theorem change_set (hb : ∀ v, 0 ≤ b v) (s : Finset I)
    (ha : ∀ j ∉ s, a j = a' j) (j : I) :
    islandVector F b a j ≤ Real.exp (2 * ∑ i ∈ s, |a i - a' i|) * islandVector F b a' j := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have he : a = a' := funext fun i => ha i (notMem_empty i)
    simp [he]
  | @insert i s hi ih =>
    let w := Function.update a i (a' i)
    have hw (k : I) (hk : k ≠ i) : a k = w k := by simp [w, hk]
    have h1 := h.one_change hb i hw j
    have h2 := ih (a := w) (by
      intro k hk
      by_cases he : k = i
      · simp [w, he]
      exact (hw k he).symm.trans (ha k (by simp [hk, he])))
    have hw' : (∑ k ∈ s, |w k - a' k|) = ∑ k ∈ s, |a k - a' k| := by
      refine sum_congr rfl fun k hk => ?_
      rw [hw k (by rintro rfl; contradiction)]
    rw [hw'] at h2
    rw [show w i = a' i by simp [w]] at h1
    rw [sum_insert hi, mul_add, Real.exp_add, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

theorem sensitivity (hb : ∀ v, 0 ≤ b v) (hd : ∀ v, b v ≤ Real.exp t * b' v)
    (ha : (∑ i, |a i - a' i|) ≤ t) (j : I) :
    islandVector F b a j ≤ Real.exp (3 * t) * islandVector F b' a' j := by
  have h1 := h.change_set (a := a) (a' := a') hb univ (by simp) j
  have h2 := h.compare_at_changes (a := a') (a' := a') (Real.exp_pos t).le hd
    (by simp) j
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [ha]))
    (h.value_nonneg _ _ _)

theorem rho_sensitivity (hb : ∀ v, 0 ≤ b v) (hb' : ∀ v, 0 ≤ b' v)
    (hd : ∀ v, b v ≤ Real.exp t * b' v)
    (ha : (∑ i, |a i - a' i|) ≤ t) (j : I) :
    F b (islandVector F b a) j ≤ Real.exp (3 * t) * F b' (islandVector F b' a') j := by
  have ht : 0 ≤ t := (sum_nonneg fun _ _ => abs_nonneg _).trans ha
  have hbb (v) : b v ≤ Real.exp (3 * t) * b' v :=
    (hd v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hb' v))
  simpa only [zero_div, add_zero] using h.compare b b' (islandVector F b a)
    (islandVector F b' a') (Real.exp (3 * t)) 0 (Real.exp_pos _).le le_rfl hbb
    (fun i => (h.sensitivity hb hd ha i).trans_eq (add_zero _).symm) j

end
end Endpoint.PaletteFloor.IsAggregator
