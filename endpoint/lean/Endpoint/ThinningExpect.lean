import Endpoint.ThinningExpectIntegral
import Endpoint.ThinningExpectCard
import Endpoint.ThinningMomentPair

/-! # Expected untruncated mass on regular assignments -/

open Finset

namespace Endpoint.Thinning
open Reports

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {s U realSlots : Finset V} {r δ : ℝ} {x : V → Option C}

/-- For each color count pairs of holders in the available real slots.
The denominator uses the number of original holders, including virtual slots. -/
theorem color_mean_lower (hU : U ⊆ s) (hr : 0 < r) (hrδ : r ≤ δ)
    (hδ : δ ≤ 1) (c : C) :
    r / 8 * ((((holders s x c).card - 1 : ℕ) : ℝ) -
      2 * (((holders s x c).card : ℝ) - (holders (U ∩ realSlots) x c).card)) ≤
    avg U δ (fun R => ((holders R x c ∩ realSlots).card.choose 2 : ℝ) *
      pairIntegral r (holders R x c).card) := by
  let D := holders (U ∩ realSlots) x c
  let H := holders s x c
  have hd : D ⊆ U := (filter_subset _ _).trans inter_subset_left
  have hdh : D ⊆ H := filter_subset_filter _ (inter_subset_left.trans hU)
  have h := expected_pairs_lower hr hrδ (card_le_card hdh)
  rw [← expect_choose_two hd δ, ← avg_mul] at h
  refine h.trans (sum_le_sum fun R hR => ?_)
  have hrs := mem_powerset.mp hR
  have hsub : holders R x c ⊆ H := filter_subset_filter _ (hrs.trans hU)
  have he : D ∩ R = holders R x c ∩ realSlots := by
    ext i
    simp only [D,holders,mem_filter,mem_inter]
    exact ⟨fun h => ⟨⟨h.2,h.1.2⟩,h.1.1.2⟩,fun h =>
      ⟨⟨⟨hrs h.1.1,h.2⟩,h.1.2⟩,h.1.1⟩⟩
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg U δ (hr.le.trans hrδ) hδ R)
  dsimp only
  rw [he]
  rcases Nat.eq_zero_or_pos H.card with h0|hp
  · have hh : (holders R x c ∩ realSlots).card = 0 :=
      Nat.eq_zero_of_le_zero ((card_le_card (inter_subset_left.trans hsub)).trans_eq h0)
    simp [hh]
  exact mul_le_mul_of_nonneg_left
    (pairIntegral_lower hr (hrδ.trans hδ) (card_le_card hsub) hp) (Nat.cast_nonneg _)

variable [Fintype C]

theorem sum_color_estimate (hU : U ⊆ s) (hs : s.card ≤ Fintype.card C)
    (hx : ∀ i ∈ U ∩ realSlots, x i ≠ none) :
    ((legal s x).card : ℝ) - 2 * (s \ (U ∩ realSlots)).card ≤
    ((Fintype.card C - s.card : ℕ) : ℝ) +
      ∑ c, ((((holders s x c).card - 1 : ℕ) : ℝ) -
      2 * (((holders s x c).card : ℝ) - (holders (U ∩ realSlots) x c).card)) := by
  have he : emptySlots (U ∩ realSlots) x = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun i h => hx i (mem_filter.mp h).1 (mem_filter.mp h).2
  have h₁ := slot_count (U ∩ realSlots) x
  rw [he,card_empty,zero_add] at h₁
  have h₂ := slot_count s x
  have h₃ : U ∩ realSlots ⊆ s := inter_subset_left.trans hU
  have h₄ : ((U ∩ realSlots).card : ℝ) = ∑ c, ((holders (U ∩ realSlots) x c).card : ℝ) :=
    by exact_mod_cast h₁
  have h₅ : (s.card : ℝ) = (emptySlots s x).card + ∑ c, ((holders s x c).card : ℝ) :=
    by exact_mod_cast h₂
  rw [legal_count s x hs, Nat.cast_add, Nat.cast_add, Nat.cast_sum, card_sdiff_of_subset h₃,
    Nat.cast_sub (card_le_card h₃), sum_sub_distrib, ← mul_sum, sum_sub_distrib]
  linarith [Nat.cast_nonneg (α := ℝ) (emptySlots s x).card]

variable [Fintype V]

/-- Lower mean bound allowing excluded slots and any sampling density
at least the nominal density. -/
theorem uncapped_mean_lower (hU : U ⊆ s) (hs : s.card ≤ Fintype.card C)
    (hx : ∀ i ∈ U ∩ realSlots, x i ≠ none) (hr : 0 < r) (hrδ : r ≤ δ) (hδ : δ ≤ 1) :
    r / 8 * (((legal s x).card : ℝ) - 2 * (s \ (U ∩ realSlots)).card) ≤
    avg U δ (fun R => ∑ y, uncappedMass s r x realSlots R y) := by
  refine (mul_le_mul_of_nonneg_left (sum_color_estimate hU hs hx)
    (by positivity : 0 ≤ r/8)).trans ?_
  rw [mul_add, mul_sum]
  have hb : r / 8 * ((Fintype.card C - s.card : ℕ) : ℝ) ≤
      ((Fintype.card C - s.card : ℕ) : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
  refine (add_le_add hb (sum_le_sum (fun c _ =>
    color_mean_lower (realSlots := realSlots) (x := x) hU hr hrδ hδ c))).trans_eq ?_
  rw [← avg_const U δ ((Fintype.card C - s.card : ℕ) : ℝ)]
  unfold avg
  rw [sum_comm (s := univ), ← sum_add_distrib]
  refine sum_congr rfl fun R hR => ?_
  dsimp only
  rw [uncappedMass_sum s r x realSlots R ((mem_powerset.mp hR).trans hU), mul_add, mul_sum]

theorem regular_mean_excluding {a : ℝ} (hU : U ⊆ s)
    (hs : s.card ≤ Fintype.card C) (hx : ∀ i ∈ realSlots, x i ≠ none)
    (hr : 0 < r) (hrδ : r ≤ δ) (hδ : δ ≤ 1)
    (ha : a * (Fintype.card C : ℝ) ≤ (legal s x).card)
    (hl : 4 * ((s \ (U ∩ realSlots)).card : ℝ) ≤ a * Fintype.card C) :
    (r * a / 16) * Fintype.card C ≤
    avg U δ (fun R => ∑ y, uncappedMass s r x realSlots R y) := by
  refine le_trans ?_ (uncapped_mean_lower hU hs
    (fun i hi => hx i (mem_inter.mp hi).2) hr hrδ hδ)
  linear_combination (r / 8) * ha + (r / 16) * hl

theorem regular_mean_lower {a : ℝ} (hs : s.card ≤ Fintype.card C)
    (hx : ∀ i ∈ realSlots, x i ≠ none) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : a * (Fintype.card C : ℝ) ≤ (legal s x).card)
    (hl : 4 * ((s \ realSlots).card : ℝ) ≤ a * Fintype.card C) :
    (r * a / 16) * Fintype.card C ≤
    avg s r (fun R => ∑ y, uncappedMass s r x realSlots R y) := by
  refine regular_mean_excluding Subset.rfl hs hx hr le_rfl hr' ha ?_
  have h : s \ (s ∩ realSlots) = s \ realSlots := by
    ext i
    simp only [mem_sdiff,mem_inter]
    tauto
  rwa [h]

end Endpoint.Thinning
