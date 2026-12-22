import Endpoint.HistoryCovTree

/-! # Counting changes of untested slots in a child coloring -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

/-- At a fixed coloring, a tree changing a prescribed coordinate is
determined by the new color at that coordinate. -/
theorem order_tree_hits (h : Record S V C t) (x : V → C) (v : V) :
    ((A.orderTrees d j h x).filter (fun y => x v ≠ y v)).card ≤ Fintype.card C := by
  let B := A.endFrame d j h
  have he {z : V → C} (hz : z ∈ A.childSpace d j h) :
      z ∈ pinned B.graph B.palette univ x :=
    mem_filter.mpr ⟨hz, fun i hi => (hi (mem_univ i)).elim⟩
  rw [← card_univ]
  refine card_le_card_of_injOn (fun y => y v) (fun _ _ => mem_univ _) ?_
  intro y hy z hz hyz
  obtain ⟨hxy, hne⟩ := mem_filter.mp hy
  obtain ⟨hx, hy', hf⟩ := (A.mem_orderTrees d j).mp hxy
  obtain ⟨_, hz', hg⟩ := (A.mem_orderTrees d j).mp (mem_filter.mp hz).1
  exact treeFlip_unique (he hx) (he hy') (he hz') hf hg (mem_univ v) hne hyz

theorem order_tree_k_symm (h : Record S V C (t+1)) (r : Fin (t+1)) (x y : V → C) :
    (A.orderForest d j t).k h r x y = (A.orderForest d j t).k h r y x := by
  have he : changed univ x y = changed univ y x := by ext; simp [changed, ne_comm]
  simp only [Insertion.Forest.k, orderForest, he]

private lemma order_tree_charge_le (h : Record S V C (t+1)) (r : Fin (t+1)) (v : V) :
    (A.orderForest d j t).charge h r v ≤
      if v ∈ A.original (schedule j h r) then 1 else 0 := by
  have hor : A.graph.Adj (schedule j h r) v → v ∈ A.original (schedule j h r) :=
    fun hv => A.sub _ (by simpa using hv)
  simp only [orderForest, charge, credit]
  split
  · split
    · split <;> norm_num
    · split
      · next hh => rw [if_pos (hor hh.1)]
      · split <;> norm_num
  · split <;> norm_num

/-- The charge counts at most one unit per original slot. There are fewer
slots than colors and at most one inversion per new color at each slot. -/
theorem order_tree_k_sum (h : Record S V C (t+1)) (r : Fin (t+1)) (x : V → C) :
    ∑ y ∈ A.orderTrees d j h x, (A.orderForest d j t).k h r x y ≤
      (Fintype.card C : ℝ) ^ 2 := by
  let D := A.original (schedule j h r)
  let T := A.orderTrees d j h x
  let q := (Fintype.card C : ℝ)
  have he (y : V → C) :
      (A.orderForest d j t).k h r x y ≤ ∑ v ∈ D, if x v ≠ y v then (1 : ℝ) else 0 := by
    change (∑ v ∈ changed univ x y, (A.orderForest d j t).charge h r v) ≤ _
    calc
      _ ≤ ∑ v ∈ changed univ x y, if v ∈ D then (1 : ℝ) else 0 :=
        sum_le_sum fun v _ => A.order_tree_charge_le d j h r v
      _ = _ := by
        rw [← sum_filter, ← sum_filter]
        congr 1
        ext v
        simp [changed, and_comm]
  calc
    _ ≤ ∑ y ∈ T, ∑ v ∈ D, if x v ≠ y v then (1 : ℝ) else 0 :=
      sum_le_sum fun y _ => he y
    _ = ∑ v ∈ D, ∑ y ∈ T, if x v ≠ y v then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ _v ∈ D, q := by
      refine sum_le_sum fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (A.order_tree_hits d j h x v)
    _ = (D.card : ℝ) * q := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.slack _).le) (Nat.cast_nonneg _)

end Endpoint.History.Frame
