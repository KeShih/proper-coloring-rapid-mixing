import Endpoint.ThinningExpect
import Endpoint.ThinningExpectSurvival

/-! # Retained mass after the size cutoff -/

open Finset

namespace Endpoint.Thinning
open Reports

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {s U realSlots : Finset V} {r δ q : ℝ} {x : V → Option C}

/-- Keep the size test in the expectation, first for one color. -/
theorem capped_color_lower (hU : U ⊆ s) (hsize : (U.card : ℝ) ≤ q)
    (hr : 0 < r) (hrδ : r ≤ δ) (hδ : δ ≤ 1) (hδ' : δ ≤ 5*r/4) (hlarge : 8 ≤ r*q)
    (c : C) :
    r / 32 * ((((holders s x c).card - 1 : ℕ) : ℝ) -
      2 * (((holders s x c).card : ℝ) - (holders (U ∩ realSlots) x c).card)) ≤
    avg U δ (fun R => if (R.card : ℝ) ≤ 2*r*q then
      ((holders R x c ∩ realSlots).card.choose 2 : ℝ) *
      pairIntegral r (holders R x c).card else 0) := by
  let D := holders (U ∩ realSlots) x c
  let H := holders s x c
  have hd : D ⊆ U := (filter_subset _ _).trans inter_subset_left
  have hdh : D ⊆ H := filter_subset_filter _ (inter_subset_left.trans hU)
  have h := expected_pairs_lower hr hrδ (card_le_card hdh)
  have hp := expect_surviving_pairs hd hsize (hr.le.trans hrδ) hδ hδ' hlarge
  have hl := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1 / (4 * r * (H.card : ℝ)))
  rw [← avg_mul] at hl
  refine le_trans (le_trans ?_ hl) (sum_le_sum fun R hR => ?_)
  · change r / 32 * ((((H.card - 1 : ℕ) : ℝ) - 2 * ((H.card : ℝ) - D.card))) ≤ _
    linear_combination h / 4
  · have hrs := mem_powerset.mp hR
    have hsub : holders R x c ⊆ H := filter_subset_filter _ (hrs.trans hU)
    have he : D ∩ R = holders R x c ∩ realSlots := by
      ext i
      simp only [D,holders,mem_filter,mem_inter]
      exact ⟨fun h => ⟨⟨h.2,h.1.2⟩,h.1.1.2⟩,fun h =>
        ⟨⟨⟨hrs h.1.1,h.2⟩,h.1.2⟩,h.1.1⟩⟩
    apply mul_le_mul_of_nonneg_left _ (prob_nonneg U δ (hr.le.trans hrδ) hδ R)
    dsimp only
    rw [he]
    split
    · rcases Nat.eq_zero_or_pos H.card with h0|hh
      · have hz : (holders R x c ∩ realSlots).card = 0 :=
          Nat.eq_zero_of_le_zero ((card_le_card (inter_subset_left.trans hsub)).trans_eq h0)
        simp [hz]
      exact mul_le_mul_of_nonneg_left
        (pairIntegral_lower hr (hrδ.trans hδ) (card_le_card hsub) hh) (Nat.cast_nonneg _)
    · simp

private theorem capped_base_lower (hsize : (U.card : ℝ) ≤ q)
    (hr : 0 < r) (hrδ : r ≤ δ) (hδ : δ ≤ 1) (hδ' : δ ≤ 5*r/4)
    (hlarge : 8 ≤ r*q) {B : ℝ} (hB : 0 ≤ B) :
    r/32 * B ≤ avg U δ (fun R => if (R.card : ℝ) ≤ 2*r*q then B else 0) := by
  have h := expect_survival (empty_subset U) (by simp) hsize (hr.le.trans hrδ) hδ hδ' hlarge
  simp only [empty_subset, true_and, card_empty, pow_zero] at h
  have h' := mul_le_mul_of_nonneg_right h hB
  rw [← avg_mul] at h'
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : r/32 ≤ 1/4) hB) ?_
  simpa only [ite_mul, one_mul, zero_mul] using h'

variable [Fintype V] [Fintype C]

theorem capped_mean_lower (hU : U ⊆ s) (hs : s.card ≤ Fintype.card C)
    (hx : ∀ i ∈ U ∩ realSlots, x i ≠ none)
    (hr : 0 < r) (hrδ : r ≤ δ) (hδ : δ ≤ 1) (hδ' : δ ≤ 5*r/4)
    (hlarge : 8 ≤ r*Fintype.card C) :
    r / 32 * (((legal s x).card : ℝ) - 2 * (s \ (U ∩ realSlots)).card) ≤
    avg U δ (fun R => ∑ y, restrictedMass s r x realSlots R y) := by
  have hu : (U.card : ℝ) ≤ Fintype.card C := by exact_mod_cast (card_le_card hU).trans hs
  refine (mul_le_mul_of_nonneg_left (sum_color_estimate hU hs hx)
    (by positivity : 0 ≤ r/32)).trans ?_
  rw [mul_add, mul_sum]
  have hb := capped_base_lower hu hr hrδ hδ hδ' hlarge (Nat.cast_nonneg (Fintype.card C - s.card))
  refine (add_le_add hb (sum_le_sum (fun c _ =>
    capped_color_lower (realSlots := realSlots) (x := x) hU hu hr hrδ hδ hδ' hlarge c))).trans_eq ?_
  unfold avg
  rw [sum_comm (s := univ), ← sum_add_distrib]
  refine sum_congr rfl fun R hR => ?_
  dsimp only
  by_cases h : (R.card : ℝ) ≤ 2*r*Fintype.card C
  · have hm (y : ReportLaw.Index V C) :
        restrictedMass s r x realSlots R y = uncappedMass s r x realSlots R y := by
      simp only [restrictedMass, restrictedWeight, uncappedMass, if_pos h]
    simp only [if_pos h, hm,uncappedMass_sum s r x realSlots R ((mem_powerset.mp hR).trans hU),
      mul_add,mul_sum]
  · simp [h,restrictedMass,restrictedWeight]

theorem regular_capped_excluding {a : ℝ} (hU : U ⊆ s)
    (hs : s.card ≤ Fintype.card C) (hx : ∀ i ∈ realSlots, x i ≠ none)
    (hr : 0 < r) (hrδ : r ≤ δ) (hδ : δ ≤ 1) (hδ' : δ ≤ 5*r/4)
    (hlarge : 8 ≤ r*Fintype.card C)
    (ha : a * (Fintype.card C : ℝ) ≤ (legal s x).card)
    (hl : 4 * ((s \ (U ∩ realSlots)).card : ℝ) ≤ a * Fintype.card C) :
    (r * a / 64) * Fintype.card C ≤
    avg U δ (fun R => ∑ y, restrictedMass s r x realSlots R y) := by
  refine le_trans ?_ (capped_mean_lower hU hs
    (fun i hi => hx i (mem_inter.mp hi).2) hr hrδ hδ hδ' hlarge)
  linear_combination (r / 32) * ha + (r / 64) * hl

/-- The size-capped mean has an explicit linear lower bound. -/
theorem regular_restricted_lower {a : ℝ} (hs : s.card ≤ Fintype.card C)
    (hx : ∀ i ∈ realSlots, x i ≠ none) (hr : 0 < r) (hr' : r ≤ 1)
    (hlarge : 8 ≤ r*Fintype.card C)
    (ha : a * (Fintype.card C : ℝ) ≤ (legal s x).card)
    (hl : 4 * ((s \ realSlots).card : ℝ) ≤ a * Fintype.card C) :
    (r * a / 64) * Fintype.card C ≤ ∑ y, u s r x realSlots y := by
  have h : s \ (s ∩ realSlots) = s \ realSlots := by
    ext i
    simp only [mem_sdiff,mem_inter]
    tauto
  refine (regular_capped_excluding Subset.rfl hs hx hr le_rfl hr' (by linarith) hlarge
    ha (by rwa [h])).trans_eq ?_
  simp only [u,avg,mul_sum]
  rw [sum_comm]

end Endpoint.Thinning
