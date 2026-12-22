import Endpoint.PaletteFloorIncomingPairCases
import Endpoint.PaletteFloorIncomingLight
import Endpoint.PaletteFloorIncomingHeavy

/-! # A uniform estimate on each incoming edge -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.PaletteHeavy
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

def pairCost (c₂ : ℕ) : ℝ := 8 * Real.exp 3 + lightCost c₂ + heavyConst

theorem pairCost_nonneg (c₂ : ℕ) : 0 ≤ pairCost c₂ := by
  unfold pairCost lightCost heavyConst
  positivity

private theorem merge_costs {a b d h r t u k q : ℝ} {D : ℕ} (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hq : 1 ≤ q) (hk : 0 ≤ k)
    (hb : b ≤ 8 * Real.exp 3 * r + 16 * t)
    (hd : d ≤ lightCost D * r + lightCost D * u)
    (hh : h ≤ heavyConst * k * r + heavyConst * q * u) :
    a + b + d + h ≤ a + pairCost D * (1 + k) * r + 16 * t + pairCost D * q * u := by
  have hp : 0 ≤ lightCost D := by unfold lightCost; positivity
  have hc := heavyConst_pos
  unfold pairCost
  linear_combination hb + hd + hh +
    (lightCost D * u) * hq +
    mul_nonneg (show 0 ≤ 8 * Real.exp 3 * q by positivity) hu +
    mul_nonneg (show 0 ≤ (8 * Real.exp 3 + lightCost D) * k + heavyConst by positivity) hr

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q d : ℕ}
    {Y : I → Finset V} {i : I} {v : V} {l : ↥(Y i)} {κ k : ℝ} {c c₂ : ℕ}

local notation "L" => (unifList q)
local notation "P" => (range q)
local notation "X" => (Ω G (unifList q))

private theorem count_recolor (x : V → ℕ) (w : V) (a : ℕ) :
    changedCount (recolor x w a) x ≤ 1 := by
  have h : (univ.filter fun j => recolor x w a j ≠ x j) ⊆ {w} := by
    intro j hj
    refine mem_singleton.mpr (by
      by_contra hn
      exact (mem_filter.mp hj).2 (by simp [recolor, hn]))
  unfold changedCount
  exact_mod_cast (card_le_card h).trans_eq (card_singleton _)

/-- All changes are charged to repeated contacts, except for the designated
exceptional sets, small islands, collision pairs, and wide parent palettes. -/
theorem incoming_pair (m : (V → ℕ) → ℝ) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1)
    (hs : ∀ x y, m x ≤ Real.exp (3 * changedCount x y) * m y)
    (hd : Near G P (Y i) d) (hsize : 20 * (c₂ * (2*d)) ≤ q) (ha : G.Adj v l.val)
    (hU : 100 * (G.neighborFinset v ∩ Y i).card ≤ q)
    (hk : 100 ≤ k) (f : (V → ℕ) → ℝ) :
    meanSquare G q f m ≤
      meanSquare G q f (fun x => if discard G P (Y i) c c₂ l x then m x else 0) +
      meanSquare G q f (fun x => if smallContact G P Y κ x i l then m x else 0) +
      meanSquare G q f (fun x => if l.val ∈ largeContacts G q Y κ c k x v then m x else 0) +
      meanSquare G q f (fun x => if q ≤ 100 * availCard G L x v then m x else 0) +
      pairCost c₂ * (1 + k) * meanSquare G q f (fun x =>
        if l.val ∈ defects (G.neighborFinset v) P x then m x else 0) +
      16 * finNormSq X (Qv G L l.val f) + pairCost c₂ * q * blockVar G P (Y i) f := by
  have hdeg : ∀ j, G.degree j + 2 ≤ q := by simpa only [card_range] using hd.spare
  have hq : (1 : ℝ) ≤ q := by
    have h := hdeg v
    exact_mod_cast (show 1 ≤ q by omega)
  have ht (x : V → ℕ) (a : ℕ) : m (recolor x l.val a) ≤ Real.exp 3 * m x := by
    refine (hs _ _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hm x).1)
    linarith only [count_recolor x l.val a]
  have hs' (x y : V → ℕ) (N : ℕ)
      (h : (univ.filter fun j => x j ≠ y j).card ≤ N) :
      m x ≤ Real.exp (3 * N) * m y :=
    (hs x y).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))) (hm y).1)
  have hk' : 0 ≤ k := by linarith
  have hcheap := incoming_cheap m hm ht hdeg ha f
  have hlight := light_pair (good := lightBranch G q (Y i) v l c₂)
    (m := m) hd hsize ha hU (fun x _ => hm x) (fun x _ y _ h => by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hs' x y _ h) (fun _ _ h => h) f
  have hheavy := heavy_test G q (Y i) v l hd hU ha hk' m f (fun x _ => hm x)
    (fun x _ y _ h => by convert hs' x y 3 h using 2; norm_num)
  have hr : 0 ≤ meanSquare G q f (fun x =>
      if l.val ∈ defects (G.neighborFinset v) P x then m x else 0) :=
    finE_nonneg _ fun x _ => mul_nonneg (sq_nonneg _) (by
      change 0 ≤ if l.val ∈ defects (G.neighborFinset v) P x then m x else 0
      split
      · exact (hm x).1
      · exact le_rfl)
  have hu : 0 ≤ blockVar G P (Y i) f := finE_nonneg _ fun _ _ => finVar_nonneg _ _
  exact (incoming_seven (c := c) (c₂ := c₂) (κ := κ) (k := k) ha m hm f).trans
    (merge_costs hu hr hq hk' hcheap hlight hheavy)

end
end Endpoint.PaletteFloor
