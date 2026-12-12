import Endpoint.PaletteFloorTotals
import Endpoint.PaletteTwoHopFlow
import Endpoint.PaletteFloorRedrawTarget

/-! # Reversing a redraw at a singleton endpoint of an island edge -/

open Finset ColoringFiveQuarters
namespace Endpoint.PaletteFloor
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {l s : V} {q : ℕ} {r : ℝ}

local notation "L" => (unifList q)
local notation "X" => (Ω G L)

private def selectedWeight (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (l s : V) (r : ℝ) (m : (V → ℕ) → ℝ) (x : V → ℕ) (a : ℕ) : ℝ :=
  if r < (availCard G (unifList q) x s : ℝ) ∧ (availCard G (unifList q) x l : ℝ) ≤ r / 4 then
    if s ∈ Link.defects (G.neighborFinset l) (range q) (recolor x s a) then m x else 0
  else 0

variable (m : (V → ℕ) → ℝ) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1)
    (ht : ∀ x a, m (recolor x s a) ≤ Real.exp 3 * m x)

include hm

private theorem direct_selected (hs : G.Adj l s) (hr : 4 ≤ r)
    (x : V → ℕ) (hx : x ∈ X) :
    (if r < (availCard G L x s : ℝ) ∧ (availCard G L x l : ℝ) ≤ r / 4 then m x else 0) ≤
      2 * ((∑ a ∈ avail G L x s, selectedWeight G q l s r m x a) /
        ((avail G L x s).card : ℝ)) := by
  unfold selectedWeight
  split
  · rename_i h
    have hp : (0 : ℝ) < (avail G L x s).card := by
      exact_mod_cast availCard_pos hx s
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ hp]
    rw [mul_comm (m x), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (defect_choices G q l s x hs hr h) (hm x).1
  · simp

include ht in
private theorem reversed_selected (l : V) (r : ℝ) (x : V → ℕ) (hx : x ∈ X) :
    (∑ a ∈ avail G L x s, selectedWeight G q l s r m (recolor x s a) (x s)) /
      ((avail G L x s).card : ℝ) ≤ Real.exp 3 *
        (if s ∈ Link.defects (G.neighborFinset l) (range q) x then m x else 0) := by
  have hp : (0 : ℝ) < (avail G L x s).card := by exact_mod_cast availCard_pos hx s
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm _ ((avail G L x s).card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  simp only [selectedWeight, recolor_same, recolor_self]
  have h0 := (hm x).1
  split
  · split
    · exact ht x a
    · simp
  · split <;> positivity

include ht in
private theorem redraw_pair_sum (hs : G.Adj l s) (hr : 4 ≤ r) (f : (V → ℕ) → ℝ) :
    (∑ x ∈ X, f x ^ 2 *
      (if r < (availCard G L x s : ℝ) ∧ (availCard G L x l : ℝ) ≤ r / 4 then m x else 0)) ≤
    4 * Real.exp 3 * (∑ x ∈ X, f x ^ 2 *
      (if s ∈ Link.defects (G.neighborFinset l) (range q) x then m x else 0)) +
      8 * ∑ x ∈ X, Qv G L s f x ^ 2 := by
  have h := TwoHop.redraw_le G (range q) s f (selectedWeight G q l s r m)
    (fun x _ a _ => by
      unfold selectedWeight
      split
      · split
        · exact hm x
        · norm_num
      · norm_num)
  let W := selectedWeight G q l s r m
  have he : (∑ x ∈ X, f x ^ 2 *
      ((∑ a ∈ avail G L x s, W (recolor x s a) (x s)) / ((avail G L x s).card : ℝ))) ≤
      Real.exp 3 * (∑ x ∈ X, f x ^ 2 *
        (if s ∈ Link.defects (G.neighborFinset l) (range q) x then m x else 0)) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (reversed_selected m hm ht l r x hx) (sq_nonneg _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (direct_selected m hm hs hr x hx) (sq_nonneg _)
  · change 2 * (2 * (∑ x ∈ X, f x ^ 2 *
      ((∑ a ∈ avail G L x s, W (recolor x s a) (x s)) / ((avail G L x s).card : ℝ))) +
        4 * ∑ x ∈ X, Qv G L s f x ^ 2) ≤ _
    linear_combination 4 * he

omit hm in
private theorem one_changed (x : V → ℕ) (s : V) (a : ℕ) :
    changedCount (recolor x s a) x ≤ 1 := by
  unfold changedCount
  have h : (univ.filter fun l => recolor x s a l ≠ x l) ⊆ {s} := by
    intro l hl
    exact mem_singleton.mpr (by
      by_contra hn
      exact (mem_filter.mp hl).2 (by simp [recolor, hn]))
  exact_mod_cast (card_le_card h).trans_eq (card_singleton _)

omit hm in
theorem redraw_pair {I : Type*} [Fintype I] {Y : I → Finset V} {S₁ : Finset V}
    {κ b χ c : ℝ} (ha : IsAggregator (aggregate G Y S₁ (range q).card κ) c)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hq : 0 < q) (hr : 4 ≤ b * χ * q) (i : I) (hs : G.Adj l s) (f : (V → ℕ) → ℝ) :
    meanSquare G q f (fun x => if b * χ * q < (availCard G L x s : ℝ) ∧
        (availCard G L x l : ℝ) ≤ b * χ * q / 4 then
          commonWeight G (range q) Y S₁ κ (10 * b * χ * q) x i / q else 0) ≤
      4 * Real.exp 3 * meanSquare G q f (fun x =>
        if s ∈ Link.defects (G.neighborFinset l) (range q) x then
          commonWeight G (range q) Y S₁ κ (10 * b * χ * q) x i / q else 0) +
      8 / q * finNormSq X (Qv G L s f) := by
  let u := fun x => commonWeight G (range q) Y S₁ κ (10 * b * χ * q) x i
  have hu (x) : 0 ≤ u x ∧ u x ≤ 1 := ⟨ha.value_nonneg _ _ _,
    ha.value_le_one (islandExcess G (range q) Y κ x)
      (b := siteWeight G (range q) (10 * b * χ * q) x) (fun _ => attenuate_le _) _⟩
  have hq' : 0 < (range q).card := by simpa
  have hd (v) : G.degree v ≤ (range q).card := by
    rw [card_range]
    exact (Nat.le_add_right _ _).trans (hdeg v)
  have hh (x a) : u (recolor x s a) ≤ Real.exp 3 * u x := by
    refine (common_sensitivity _ ha hY hq' hd (recolor x s a) x i).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hu x).1)
    linarith only [one_changed x s a]
  have hp := redraw_pair_sum (q := q) u hu hh hs hr f
  have hif (p : Prop) [Decidable p] (a : ℝ) :
      (if p then a / q else 0) = (if p then a else 0) / q := by split <;> simp
  simp only [meanSquare, finNormSq, finInner, finE, hif, ← mul_div_assoc, ← sum_div, ← sq]
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hp (Nat.cast_nonneg q)) (Nat.cast_nonneg _)) ?_
  unfold u
  exact le_of_eq (by ring)

end
end Endpoint.PaletteFloor
