import Endpoint.PaletteFloorIncomingCollisionDefinitions

/-! # Reversing a two-contact redraw in two steps -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Collision

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

local notation "L" => (unifList q : V → Finset ℕ)
local notation "X" => (Ω G L)


variable (f : (V → ℕ) → ℝ)

def charge (i : V) (W : (V → ℕ) → ℕ → ℝ) : ℝ :=
  ∑ x ∈ X, f x ^ 2 * ∑ a ∈ avail G L x i, pInv G L x i * W x a

def single (i : V) := ∑ x ∈ X, (Qv G L i f x) ^ 2

/-- Retain a free coefficient on the reversed mass. -/
theorem charge_le (i : V) (W : (V → ℕ) → ℕ → ℝ)
    (hW : ∀ x ∈ X, ∀ a ∈ avail G L x i, 0 ≤ W x a ∧ W x a ≤ 1)
    (A B : ℝ) (hs : ∀ a b w : ℝ, 0 ≤ w → w ≤ 1 →
      a ^ 2 * w ≤ A * (b ^ 2 * w) + B * (a - b) ^ 2) :
    charge G q f i W ≤
      A * charge G q f i (fun x a => W (recolor x i a) (x i)) + B * (2 * single G q f i) := by
  have hrev := sum_avail_swap G L i
    (fun x a => f (recolor x i a) ^ 2 * (pInv G L x i * W x a))
  simp only [pInv_recolor_same, recolor_same, recolor_self] at hrev
  unfold charge single
  have he : (∑ x ∈ X, ∑ a ∈ avail G L x i,
      pInv G L x i * (f x - f (recolor x i a)) ^ 2) = 2 * ∑ x ∈ X, (Qv G L i f x) ^ 2 :=
    TwoHop.redraw_energy G (range q) i f
  rw [← he]
  simp only [mul_sum]
  have hrev' := congrArg (A * ·) hrev
  simp only [mul_sum] at hrev'
  rw [← hrev']
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x hx => sum_le_sum fun a ha => ?_
  have h' := mul_le_mul_of_nonneg_left (hs (f x) (f (recolor x i a)) _
    (hW x hx a ha).1 (hW x hx a ha).2) (pInv_nonneg G L x i)
  linear_combination h'

theorem unit (x : V → ℕ) (hx : x ∈ X) (i : V) :
    ∑ _a ∈ avail G L x i, pInv G L x i = 1 := by
  have hp : 0 < ((avail G L x i).card : ℝ) := by exact_mod_cast availCard_pos hx i
  rw [sum_const, nsmul_eq_mul, pInv, availCard, mul_one_div, div_self hp.ne']

def pairCharge (l w : V) (W : (V → ℕ) → ℕ → ℕ → ℝ) : ℝ :=
  charge G q f l (fun x a => ∑ b ∈ avail G L x w, pInv G L x w * W x a b)

theorem switch (l w : V) (W : (V → ℕ) → ℕ → ℕ → ℝ) :
    pairCharge G q f l w W = pairCharge G q f w l (fun x b a => W x a b) := by
  unfold pairCharge charge
  refine sum_congr rfl fun x _ => congrArg (f x ^ 2 * ·) ?_
  simp only [mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (pInv G L x l)]

theorem first (l w : V) (hn : ¬ G.Adj l w) (W : (V → ℕ) → ℕ → ℕ → ℝ)
    (hW : ∀ x ∈ X, ∀ a ∈ avail G L x l, ∀ b ∈ avail G L x w, 0 ≤ W x a b ∧ W x a b ≤ 1)
    (A B : ℝ) (hs : ∀ a b z : ℝ, 0 ≤ z → z ≤ 1 →
      a ^ 2 * z ≤ A * (b ^ 2 * z) + B * (a - b) ^ 2) :
    pairCharge G q f l w W ≤
      A * pairCharge G q f l w (fun x a b => W (recolor x l a) (x l) b) +
      B * (2 * single G q f l) := by
  let U := fun x a => ∑ b ∈ avail G L x w, pInv G L x w * W x a b
  have hu (x) (hx : x ∈ X) (a) (ha : a ∈ avail G L x l) : 0 ≤ U x a ∧ U x a ≤ 1 := by
    refine ⟨sum_nonneg fun b hb => mul_nonneg (pInv_nonneg G L x w) (hW x hx a ha b hb).1,
      le_trans ?_ (unit G q x hx w).le⟩
    exact sum_le_sum fun b hb =>
      mul_le_of_le_one_right (pInv_nonneg G L x w) (hW x hx a ha b hb).2
  have h := charge_le G q f l U hu A B hs
  simp only [U,avail_recolor_nonadj L hn, pInv_recolor_nonadj L hn] at h
  exact h

theorem reverse (l w : V) (hn : ¬ G.Adj l w) (W : (V → ℕ) → ℕ → ℕ → ℝ)
    (hW : ∀ x ∈ X, ∀ a ∈ avail G L x l, ∀ b ∈ avail G L x w, 0 ≤ W x a b ∧ W x a b ≤ 1) :
    pairCharge G q f l w W ≤
      2 * pairCharge G q f w l (fun x b a => W (recolor (recolor x w b) l a)
        (recolor x w b l) (x w)) +
      8 * (single G q f l + single G q f w) := by
  have ha := first G q f l w hn W hW (4/3) 4 (by
    intro a b z hz hz'
    linear_combination (1/3) * mul_nonneg hz (sq_nonneg (3*a - 4*b)) +
      4 * mul_nonneg (sub_nonneg.mpr hz') (sq_nonneg (a-b)))
  rw [switch] at ha
  rw [switch G q f l w] at ha
  let U := fun x b a => W (recolor x l a) (x l) b
  have hu (x) (hx : x ∈ X) (b) (hb : b ∈ avail G L x w) (a) (hc : a ∈ avail G L x l) :
      0 ≤ U x b a ∧ U x b a ≤ 1 := by
    apply hW _ (recolor_mem_Ω hx hc)
    · rw [avail_recolor_same]
      exact self_mem_avail hx l
    · rw [avail_recolor_nonadj L hn]
      exact hb
  have hb := first G q f w l (fun h => hn h.symm) U hu (3/2) 3 (by
    intro a b z hz hz'
    linear_combination (1/2) * mul_nonneg hz (sq_nonneg (2*a - 3*b)) +
      3 * mul_nonneg (sub_nonneg.mpr hz') (sq_nonneg (a-b)))
  unfold U at hb
  rw [switch G q f l w]
  linear_combination ha + (4/3) * hb

end
end Endpoint.PaletteFloor.Collision
