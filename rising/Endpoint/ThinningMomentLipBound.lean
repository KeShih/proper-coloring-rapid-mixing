import Endpoint.ThinningMomentLipIntegral

/-! # One new holder in a restricted pair report -/

namespace Endpoint.Thinning

open Finset Reports
noncomputable section

/-- The new pairs contribute at most a linear number of terms of order
`1/j`. Existing pairs lose at most order `1/j²` per pair. The argument also
allows a virtual holder, which gives no new pairs. -/
private theorem pair_change {j a b : ℕ} {r u v : ℝ} (hr : 0 < r)
    (ha : a ≤ j) (hb : b = a ∨ b = a + 1)
    (hv : 0 ≤ v)
    (hu : u ≤ 2 / r^2 * (1 / (((j-2 : ℕ) : ℝ)+1)))
    (hdrop : 0 ≤ u - v ∧
      u - v ≤ 2 / r^3 * (1 / ((((j-2 : ℕ) : ℝ)+1)*(((j-2 : ℕ) : ℝ)+2)))) :
    |(b.choose 2 : ℝ) * v - (a.choose 2 : ℝ) * u| ≤ 4 / r^2 + 4 / r^3 := by
  let k := j - 2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hj : (a : ℝ) ≤ k + 2 := by
    exact_mod_cast (show a ≤ k + 2 by unfold k; omega)
  have hnew : (b.choose 2 : ℝ) - a.choose 2 ≤ a ∧
      0 ≤ (b.choose 2 : ℝ) - a.choose 2 := by
    rcases hb with rfl | rfl
    · simp
    · rw [Nat.choose_succ_succ a 1, Nat.choose_one_right, Nat.cast_add]
      constructor <;> linarith
  have hold : (a.choose 2 : ℝ) ≤ ((k : ℝ) + 2)^2 :=
    le_trans (by exact_mod_cast Nat.choose_le_pow a 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
  have h₁ : ((b.choose 2 : ℝ) - a.choose 2) * v ≤ 4 / r^2 := by
    calc
      _ ≤ ((k : ℝ)+2) * (2 / r^2 * (1 / ((k : ℝ)+1))) :=
        mul_le_mul (hnew.1.trans hj) ((sub_nonneg.mp hdrop.1).trans hu)
          hv (by positivity)
      _ ≤ _ := by field_simp; linarith
  have h₂ : (a.choose 2 : ℝ) * (u - v) ≤ 4 / r^3 := by
    calc
      _ ≤ ((k : ℝ)+2)^2 * (2 / r^3 * (1 / (((k : ℝ)+1)*((k : ℝ)+2)))) :=
        mul_le_mul hold hdrop.2 hdrop.1 (sq_nonneg _)
      _ ≤ _ := by field_simp; linarith
  have h₃ := mul_nonneg hnew.2 hv
  have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (a.choose 2)) hdrop.1
  rw [abs_le]
  constructor
  · linarith only [h₂, h₃, show 0 ≤ 4 / r^2 by positivity]
  · linarith only [h₁, h₄, show 0 ≤ 4 / r^3 by positivity]

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

def restrictedPairTotal (r : ℝ) (x : V → Option C) (realSlots R : Finset V) (c : C) : ℝ :=
  (((holders R x c ∩ realSlots).card.choose 2) : ℝ) * pairIntegral r (holders R x c).card

private theorem holder_change (r : ℝ) (x : V → Option C) (realSlots : Finset V)
    (hr : 0 < r) (hr' : r ≤ 1) {R : Finset V} {i : V} (hi : i ∉ R)
    {c : C} (hx : x i = some c) :
    |restrictedPairTotal r x realSlots (insert i R) c -
      restrictedPairTotal r x realSlots R c| ≤ 4 / r^2 + 4 / r^3 := by
  have hE : holders (insert i R) x c = insert i (holders R x c) := by
    simp [holders, filter_insert, hx]
  have hn : i ∉ holders R x c := fun h => hi (mem_filter.mp h).1
  have hcase : ((insert i (holders R x c)) ∩ realSlots).card =
      (holders R x c ∩ realSlots).card ∨
      ((insert i (holders R x c)) ∩ realSlots).card =
      (holders R x c ∩ realSlots).card + 1 := by
    by_cases hm : i ∈ realSlots
    · right
      have ht : (insert i (holders R x c)) ∩ realSlots =
          insert i (holders R x c ∩ realSlots) := by
        ext j
        by_cases hj : j = i <;> simp [hj, hm]
      rw [ht, card_insert_of_notMem (fun h => hn (mem_inter.mp h).1)]
    · left
      congr 1
      ext j
      by_cases hj : j = i <;> simp [hj, hm]
  unfold restrictedPairTotal
  rw [hE, card_insert_of_notMem hn]
  exact pair_change hr (card_le_card inter_subset_left) hcase
    (pairIntegral_nonneg hr hr' _) (pairIntegral_upper hr hr' _) (pairIntegral_drop hr hr' _)

private theorem no_holder_change (r : ℝ) (x : V → Option C) (realSlots R : Finset V)
    (i : V) (c : C) (hx : x i ≠ some c) :
    restrictedPairTotal r x realSlots (insert i R) c -
      restrictedPairTotal r x realSlots R c = 0 := by
  simp [restrictedPairTotal, holders, filter_insert, hx]

theorem restrictedPairTotal_insert [Fintype C]
    (r : ℝ) (x : V → Option C) (realSlots : Finset V)
    (hr : 0 < r) (hr' : r ≤ 1) {R : Finset V} {i : V} (hi : i ∉ R) :
    |(∑ c, restrictedPairTotal r x realSlots (insert i R) c) -
      (∑ c, restrictedPairTotal r x realSlots R c)| ≤ 4 / r^2 + 4 / r^3 := by
  rw [← sum_sub_distrib]
  cases hx : x i with
  | none =>
    rw [sum_eq_zero (fun c _ => no_holder_change _ _ _ _ _ c (by simp [hx])), abs_zero]
    positivity
  | some c =>
    rw [sum_eq_single_of_mem c (mem_univ _) (fun a _ ha =>
      no_holder_change _ _ _ _ _ a (by simp [hx, Ne.symm ha]))]
    exact holder_change r x realSlots hr hr' hi hx

end
end Endpoint.Thinning
