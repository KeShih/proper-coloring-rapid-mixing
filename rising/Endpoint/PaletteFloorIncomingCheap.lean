import Endpoint.PaletteFloorNormalization
import Endpoint.PaletteTwoHopFlow
import Endpoint.LinkDefects

/-! # Redrawing an incoming contact with a small palette intersection -/

open Finset ColoringFiveQuarters

namespace Endpoint.PaletteFloor

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} {v l : V}

local notation "L" => (unifList q)
local notation "X" => (Ω G (unifList q))

/-- Apart from the old color, any choice outside the parent palette
repeats a color of a different neighbor of the parent. -/
theorem cheap_choices (hdeg : ∀ i, G.degree i + 2 ≤ q) (hadj : G.Adj v l)
    (x : V → ℕ)
    (h : ((avail G L x v ∩ avail G L x l).card : ℝ) < (availCard G L x l : ℝ) / 4) :
    (availCard G L x l : ℝ) ≤ 4 * (((avail G L x l).filter fun c =>
      l ∈ Link.defects (G.neighborFinset v) (range q) (recolor x l c)).card : ℝ) := by
  let A := avail G L x l
  let B := avail G L x v ∩ A
  let D := A.filter fun c =>
    l ∈ Link.defects (G.neighborFinset v) (range q) (recolor x l c)
  have sub : A ⊆ insert (x l) B ∪ D := by
    intro c hc
    by_cases he : c ∈ insert (x l) B
    · exact mem_union_left _ he
    have hn : ¬ ∀ w, G.Adj v w → x w ≠ c := fun H =>
      he (mem_insert_of_mem (mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hc).1, H⟩, hc⟩))
    push Not at hn
    obtain ⟨w, hw, heq⟩ := hn
    have hw' : w ≠ l := by
      rintro rfl
      exact he (mem_insert.mpr (.inl heq.symm))
    refine mem_union_right _ (mem_filter.mpr ⟨hc, mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr
      hadj, .inr ⟨w, (G.mem_neighborFinset ..).mpr hw, hw', ?_⟩⟩⟩)
    simpa [recolor, hw'] using heq
  have hc : (A.card : ℝ) ≤ B.card + 1 + (D.card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_insert_le _ _) D.card))
  have hp : 2 ≤ A.card := by
    have hp := availCard_ge_sub_degree G L x l
    rw [unifList, card_range] at hp
    change 2 ≤ availCard G L x l
    have := hdeg l
    omega
  have hp' : (2 : ℝ) ≤ A.card := by exact_mod_cast hp
  change (B.card : ℝ) < (A.card : ℝ) / 4 at h
  change (A.card : ℝ) ≤ 4 * (D.card : ℝ)
  linarith only [h, hc, hp']

private def cheapWeight (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (v l : V)
    (m : (V → ℕ) → ℝ) (x : V → ℕ) (a : ℕ) : ℝ :=
  if ((avail G (unifList q) x v ∩ avail G (unifList q) x l).card : ℝ) <
     (availCard G (unifList q) x l : ℝ) / 4 ∧
     l ∈ Link.defects (G.neighborFinset v) (range q) (recolor x l a) then m x else 0

variable (m : (V → ℕ) → ℝ) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1)
    (ht : ∀ x a, m (recolor x l a) ≤ Real.exp 3 * m x)

include hm

private theorem cheap_forward (hdeg : ∀ i, G.degree i + 2 ≤ q) (hadj : G.Adj v l)
    (x : V → ℕ) (hx : x ∈ X) :
    (if ((avail G L x v ∩ avail G L x l).card : ℝ) < (availCard G L x l : ℝ) / 4
      then m x else 0) ≤
      4 * ((∑ a ∈ avail G L x l, cheapWeight G q v l m x a) /
        ((avail G L x l).card : ℝ)) := by
  split
  · rename_i h
    have hp : (0 : ℝ) < (avail G L x l).card := by exact_mod_cast availCard_pos hx l
    simp only [cheapWeight, h, true_and]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ hp]
    rw [mul_comm (m x), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cheap_choices hdeg hadj x h) (hm x).1
  · rename_i h
    simp [cheapWeight, h]

include ht in
private theorem cheap_reverse (v : V) (x : V → ℕ) (hx : x ∈ X) :
    (∑ a ∈ avail G L x l, cheapWeight G q v l m (recolor x l a) (x l)) /
      ((avail G L x l).card : ℝ) ≤ Real.exp 3 *
        (if l ∈ Link.defects (G.neighborFinset v) (range q) x then m x else 0) := by
  have hp : (0 : ℝ) < (avail G L x l).card := by exact_mod_cast availCard_pos hx l
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm _ ((avail G L x l).card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  simp only [cheapWeight, recolor_same, recolor_self]
  split
  · rename_i h
    rw [if_pos h.2]
    exact ht x a
  · have := (hm x).1
    split <;> positivity

include ht in
/-- A one-site redraw handles contacts whose intersection with the
parent palette occupies less than a quarter of their own palette. -/
theorem incoming_cheap (hdeg : ∀ i, G.degree i + 2 ≤ q) (hadj : G.Adj v l)
    (f : (V → ℕ) → ℝ) :
    meanSquare G q f (fun x => if ((avail G L x v ∩ avail G L x l).card : ℝ) <
      (availCard G L x l : ℝ) / 4 then m x else 0) ≤
    8 * Real.exp 3 * meanSquare G q f (fun x =>
      if l ∈ Link.defects (G.neighborFinset v) (range q) x then m x else 0) +
      16 * finNormSq X (Qv G L l f) := by
  let W := cheapWeight G q v l m
  have hw (x) (_ : x ∈ X) (a) (_ : a ∈ avail G L x l) : 0 ≤ W x a ∧ W x a ≤ 1 := by
    unfold W cheapWeight
    split
    · exact hm x
    · norm_num
  have hh := TwoHop.redraw_le G (range q) l f W hw
  have hb : (∑ x ∈ X, f x ^ 2 *
      ((∑ a ∈ avail G L x l, W (recolor x l a) (x l)) / ((avail G L x l).card : ℝ))) ≤
      Real.exp 3 * (∑ x ∈ X, f x ^ 2 *
        (if l ∈ Link.defects (G.neighborFinset v) (range q) x then m x else 0)) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cheap_reverse m hm ht v x hx) (sq_nonneg _)
  simp only [meanSquare, finNormSq, finInner, finE, ← mul_div_assoc, ← add_div, ← sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cheap_forward m hm hdeg hadj x hx) (sq_nonneg _)
  · change 4 * (2 * (∑ x ∈ X, f x ^ 2 *
      ((∑ a ∈ avail G L x l, W (recolor x l a) (x l)) / ((avail G L x l).card : ℝ))) +
        4 * ∑ x ∈ X, Qv G L l f x ^ 2) ≤ _
    linear_combination 8 * hb

end
end Endpoint.PaletteFloor
