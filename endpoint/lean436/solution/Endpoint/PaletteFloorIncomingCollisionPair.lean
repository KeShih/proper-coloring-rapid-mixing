import Endpoint.PaletteFloorIncomingCollisionFlow
import Endpoint.PaletteFloorIncomingCollisionRepeat

/-! # The reverse event identifies two equal neighboring colors -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Collision

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

local notation "L" => (unifList q : V → Finset ℕ)
local notation "X" => (Ω G L)

variable (v : V) (f m : (V → ℕ) → ℝ) (T : (V → ℕ) → Finset V)

local notation "N" => (G.neighborFinset v)

def selected (l w : V) (x : V → ℕ) (a b : ℕ) : ℝ :=
  if l ∈ T x ∧ w ∈ T x ∧ a = b ∧ a ∈ avail G L x v then m x else 0

def forward (l w : V) (x : V → ℕ) : ℝ :=
  if l ∈ T x ∧ w ∈ T x ∧ l ≠ w ∧ ¬ G.Adj l w then m x * pairMass G q v x l w else 0

def imageWeight (l w : V) (x : V → ℕ) : ℝ :=
  Real.exp 6 * m x * if twin G v x l w then 1 else 0

private theorem differs (x : V → ℕ) (w l : V) (b a : ℕ) :
    (univ.filter fun i => recolor (recolor x w b) l a i ≠ x i).card ≤ 2 := by
  refine le_trans (card_le_card (t := {l,w}) ?_) (card_le_two)
  intro i hi
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  exact (mem_filter.mp hi).2 (by rw [recolor_apply_ne _ h.1,recolor_apply_ne _ h.2])

theorem reverse_weight (hm : ∀ x ∈ X, 0 ≤ m x ∧ m x ≤ 1)
    (hs : ∀ x ∈ X, ∀ y ∈ X, (univ.filter fun i : V => x i ≠ y i).card ≤ 2 →
      m x ≤ Real.exp 6 * m y)
    {l w : V} (hlw : l ≠ w) (hn : ¬ G.Adj l w)
    (x : V → ℕ) (hx : x ∈ X) (b : ℕ) (hb : b ∈ avail G L x w)
    (a : ℕ) (ha : a ∈ avail G L x l) :
    selected G q v m T l w (recolor (recolor x w b) l a)
      (recolor x w b l) (x w) ≤ imageWeight G v m l w x := by
  let y := recolor (recolor x w b) l a
  have hh : ¬ G.Adj w l := fun h => hn h.symm
  have ha' : a ∈ avail G L (recolor x w b) l := by
    rw [avail_recolor_nonadj L hh]
    exact ha
  have hy : y ∈ X := recolor_mem_Ω (recolor_mem_Ω hx hb) ha'
  rw [selected, recolor_apply_ne _ hlw]
  split
  · rename_i h
    have he : twin G v x l w := by
      refine ⟨hlw, h.2.2.1, ?_⟩
      intro i hi hi'
      by_contra hi''
      rw [not_or] at hi''
      have hv : x l ∈ avail G L y v := h.2.2.2
      rw [avail, mem_filter] at hv
      apply hv.2 i ((G.mem_neighborFinset v i).mp hi)
      unfold y
      rw [recolor_apply_ne _ hi''.1,recolor_apply_ne _ hi''.2,hi']
    rw [imageWeight, if_pos he, mul_one]
    exact hs y hy x hx (differs x w l b a)
  · have hp := (hm x hx).1
    unfold imageWeight
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hp) (by split <;> norm_num)

theorem marginal (g : (V → ℕ) → ℝ) (l w : V) :
    pairCharge G q f l w (fun x _ _ => g x) = ∑ x ∈ X, f x ^ 2 * g x := by
  unfold pairCharge charge
  refine sum_congr rfl fun x hx => congrArg (f x ^ 2 * ·) ?_
  simp only [← sum_mul, unit G q x hx, one_mul]

theorem pair (hm : ∀ x ∈ X, 0 ≤ m x ∧ m x ≤ 1)
    (hs : ∀ x ∈ X, ∀ y ∈ X, (univ.filter fun i : V => x i ≠ y i).card ≤ 2 →
      m x ≤ Real.exp 6 * m y)
    (l w : V) :
    (∑ x ∈ X, f x ^ 2 * forward G q v m T l w x) ≤
      2 * (∑ x ∈ X, f x ^ 2 * imageWeight G v m l w x) +
      8 * (single G q f l + single G q f w) := by
  by_cases h : l ≠ w ∧ ¬ G.Adj l w
  · have hforward : (∑ x ∈ X, f x ^ 2 * forward G q v m T l w x) =
        pairCharge G q f l w (selected G q v m T l w) := by
      unfold pairCharge charge
      refine sum_congr rfl fun x _ => congrArg (f x ^ 2 * ·) ?_
      unfold forward
      by_cases hl : l ∈ T x
      · by_cases hw : w ∈ T x
        · rw [if_pos ⟨hl,hw,h⟩]
          simp only [pairMass,selected,hl,hw,true_and,mul_sum]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          split <;> ring
        · simp [selected, hw]
      · simp [selected, hl]
    rw [hforward, ← marginal G q f (imageWeight G v m l w) w l]
    have hsel (x) (hx : x ∈ X) (a) (_ : a ∈ avail G L x l)
        (b) (_ : b ∈ avail G L x w) :
        0 ≤ selected G q v m T l w x a b ∧ selected G q v m T l w x a b ≤ 1 := by
      unfold selected
      split
      · exact hm x hx
      · norm_num
    refine (reverse G q f l w h.2 _ hsel).trans (add_le_add
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
    unfold pairCharge charge
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
        (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
          (reverse_weight G q v m T hm hs h.1 h.2 x hx b hb a ha)
          (pInv_nonneg G L x l)) (pInv_nonneg G L x w)) (sq_nonneg _)
  · have hf (x) : forward G q v m T l w x = 0 := by simp [forward,h]
    simp only [hf,mul_zero,sum_const_zero]
    refine add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun x hx => ?_)) ?_
    · have hp := (hm x hx).1
      unfold imageWeight
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (Real.exp_pos _).le hp)
        (by split <;> norm_num))
    · unfold single
      exact mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _))

end
end Endpoint.PaletteFloor.Collision
