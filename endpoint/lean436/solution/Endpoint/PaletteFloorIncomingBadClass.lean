import Endpoint.PaletteFloorIncomingBadClassPrice

/-! # Size of the color class seen by a specified row -/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C} {P : Finset C}
  {τ : (V → C) → ℝ} {A : ℝ} {d : ℕ}

theorem Dense.class_mean (hd : Dense G P L d) (htilt : Tilt G L A τ)
    (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x)
    (hscale : 768 * A * d ≤ (P.card : ℝ)) (l : V) :
    ∑ x ∈ Ω G L, τ x * (users x (x l)).card ≤ 20000 * A * ∑ x ∈ Ω G L, τ x := by
  have hh := ClassMass.mean (G := G) (L := L) (Subset.refl _) ht
    (by positivity : 0 ≤ 9784 * A) l (ClassMass.mark_price hd htilt hA ht hscale l)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg ht))

theorem Dense.class_tail (hd : Dense G P L d) (htilt : Tilt G L A τ)
    (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x)
    (hscale : 768 * A * d ≤ (P.card : ℝ)) {c₂ : ℕ} (hc : 20000000 * A ≤ (c₂ : ℝ))
    (l : V) :
    1000 * (∑ x ∈ Ω G L with c₂ < (users x (x l)).card, τ x) ≤ ∑ x ∈ Ω G L, τ x := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 20000 * A)
  refine le_trans ?_ (hd.class_mean htilt hA ht hscale l)
  rw [← mul_assoc, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x => c₂ < (users x (x l)).card) (Ω G L))
    fun y hy _ => mul_nonneg (ht y hy) (Nat.cast_nonneg _))
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hx,hk⟩ := mem_filter.mp hx
  rw [mul_comm (τ x)]
  apply mul_le_mul_of_nonneg_right _ (ht _ hx)
  exact (show 20000 * A * 1000 ≤ c₂ by linarith).trans (Nat.cast_le.mpr hk.le)

end Endpoint.Release
