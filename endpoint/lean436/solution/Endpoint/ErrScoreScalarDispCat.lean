import Endpoint.JointReportDraw

/-! # Two restricted masks from one categorical draw -/

open Finset
noncomputable section

namespace Endpoint.JointReport

variable {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
  (s : Finset V)

private lemma slot_product (r : ℝ) {Q : Finset V} (hQ : Q ⊆ s) :
    (∏ i, if i ∈ s then if i ∈ Q then r else 1 - r else 1) =
      Thinning.prob s r Q := by
  rw [prod_ite_mem, univ_inter, prod_ite]
  have h₁ : s.filter (fun i => i ∈ Q) = Q := by
    ext i
    exact mem_filter.trans ⟨And.right, fun h => ⟨hQ h,h⟩⟩
  have h₂ : s.filter (fun i => i ∉ Q) = s \ Q := by ext; simp
  rw [h₁, h₂, prod_const, prod_const, Thinning.prob]

private lemma other_tags (p : T → ℝ) (hp : ∑ a, p a = 1) {t u : T} (htu : t ≠ u) :
    (∑ a, if a ≠ t ∧ a ≠ u then p a else 0) = 1 - p t - p u := by
  calc
    _ = ∑ a, (p a - (if a = t then p a else 0) - (if a = u then p a else 0)) := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ht : a = t
      · simp [ht, htu]
      by_cases hu : a = u
      · simp [hu, htu.symm]
      simp [ht, hu]
    _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, hp, Fintype.sum_ite_eq', Fintype.sum_ite_eq']

private lemma pair_atom (p : T → ℝ) (hp : ∑ a, p a = 1) {t u : T}
    (htu : t ≠ u) (hr : 1 - p t ≠ 0) {Q R : Finset V} (hQ : Q ⊆ s) (hR : R ⊆ s \ Q) :
    (∑ w : V → T with mask s t w = Q ∧ mask s u w = R, ∏ i, p (w i)) =
      Thinning.prob s (p t) Q * Thinning.prob (s \ Q) (p u / (1 - p t)) R := by
  let g (i : V) (a : T) :=
    if (i ∈ s ∧ a = t ↔ i ∈ Q) ∧ (i ∈ s ∧ a = u ↔ i ∈ R) then p a else 0
  have hsum (i : V) : ∑ a, g i a =
      (if i ∈ s then if i ∈ Q then p t else 1 - p t else 1) *
      (if i ∈ s \ Q then if i ∈ R then p u / (1 - p t) else 1 - p u / (1 - p t) else 1) := by
    by_cases hi : i ∈ s
    · by_cases hj : i ∈ Q
      · have hk : i ∉ R := fun h => (mem_sdiff.mp (hR h)).2 hj
        simp [g, hi, hj, hk]
        rw [Fintype.sum_eq_single t]
        · simp [htu]
        · intro a ha
          simp [ha]
      by_cases hk : i ∈ R
      · simp only [g, hi, hj, hk, true_and, iff_false, iff_true, mem_sdiff, not_false_eq_true,
          if_true, if_false]
        rw [mul_div_cancel₀ _ hr]
        rw [Fintype.sum_eq_single u]
        · simp [htu.symm]
        · intro a ha
          simp [ha]
      · simp only [g, hi, hj, hk, true_and, iff_false, mem_sdiff, not_false_eq_true,
          if_true, if_false]
        rw [other_tags p hp htu, mul_sub, mul_one, mul_div_cancel₀ _ hr]
    · have hj : i ∉ Q := fun h => hi (hQ h)
      have hk : i ∉ R := fun h => hi (mem_sdiff.mp (hR h)).1
      simp [g, hi, hj, hk, hp]
  calc
    _ = ∑ w : V → T, ∏ i, g i (w i) := by
      rw [sum_filter]
      refine sum_congr rfl fun w _ => ?_
      simp only [g, Fintype.prod_ite_zero, forall_and, Finset.ext_iff, mask, mem_filter]
    _ = ∏ i, ∑ a, g i a := (Fintype.prod_sum g).symm
    _ = _ := by
      simp_rw [hsum]
      rw [prod_mul_distrib, slot_product s _ hQ, slot_product _ _ hR]

/-- The joint law of any two distinct labels in a product of categorical draws.
The second mask is sampled on the complement of the first. -/
theorem pair_marginal (p : T → ℝ) (hp : ∑ a, p a = 1) {t u : T}
    (htu : t ≠ u) (hr : 1 - p t ≠ 0) (f : Finset V → Finset V → ℝ) :
    Masks.avg (fun w : V → T => ∏ i, p (w i)) (fun w => f (mask s t w) (mask s u w)) =
      Thinning.avg s (p t) (fun Q => Thinning.avg (s \ Q) (p u / (1 - p t)) (f Q)) := by
  have hmap : ∀ w ∈ univ, mask s t w ∈ s.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  rw [Masks.avg, ← sum_fiberwise_of_maps_to hmap, Thinning.avg]
  apply sum_congr rfl
  intro Q hQ
  have hmap' : ∀ w ∈ univ.filter (fun w => mask s t w = Q),
      mask s u w ∈ (s \ Q).powerset := by
    intro w hw
    rw [← (mem_filter.mp hw).2, mem_powerset]
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
      fun h => disjoint_left.mp (disjoint_mask s htu w) h hi⟩
  rw [← sum_fiberwise_of_maps_to hmap', Thinning.avg, mul_sum]
  apply sum_congr rfl
  intro R hR
  rw [← mul_assoc, ← pair_atom s p hp htu hr (mem_powerset.mp hQ) (mem_powerset.mp hR),
    filter_filter, sum_mul]
  exact sum_congr rfl fun w hw => by
    obtain ⟨hu, hv⟩ := (mem_filter.mp hw).2
    rw [hu, hv]

theorem categorical_pair {ρ : ℝ} (hρ : 0 ≤ ρ) (hs : 9 * ρ ≤ 1/8)
    (f : Finset V → Finset V → ℝ) :
    Masks.avg (categorical s hρ hs).μ
      (fun w => f ((categorical s hρ hs).R w 0) ((categorical s hρ hs).R w 1)) =
      Thinning.avg s ρ (fun Q => Thinning.avg (s \ Q) (ρ / (1 - ρ)) (f Q)) :=
  pair_marginal s (tagProb ρ) (tagProb_sum ρ) (t := tag 0) (u := tag 1) (by decide)
    (by change 1 - ρ ≠ 0; linarith) f

end Endpoint.JointReport
