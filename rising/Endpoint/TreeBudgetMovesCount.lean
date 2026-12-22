import Endpoint.OrderForest

/-! # Counting active tree inversions at the last report -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical

namespace Endpoint.History.Frame

open Pinning Insertion

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

/-- For a fixed starting coloring, the new color at a changed vertex
determines the entire tree inversion. -/
theorem order_vertex_count (k : Record S V C t) (x : V → C) (v : V) :
    ((A.orderTrees d j k x).filter (fun y => x v ≠ y v)).card ≤ Fintype.card C := by
  let B := A.finish d (schedule j k) k.2
  have aux {z : V → C} (hz : z ∈ A.childSpace d j k) :
      z ∈ pinned B.graph B.palette univ x :=
    mem_filter.mpr ⟨hz, fun i hi => (hi (mem_univ i)).elim⟩
  rw [← card_univ]
  refine card_le_card_of_injOn (fun y => y v) (fun _ _ => mem_univ _) ?_
  intro y hy z hz he
  obtain ⟨hy, hne⟩ := mem_filter.mp hy
  obtain ⟨hx, hy, hxy⟩ := (A.mem_orderTrees d j).mp hy
  obtain ⟨_, hz, hxz⟩ := (A.mem_orderTrees d j).mp (mem_filter.mp hz).1
  exact treeFlip_unique (aux hx) (aux hy) (aux hz) hxy hxz (mem_univ v) hne he

lemma order_charge_slot (k : Record S V C (t+1)) (v : V) :
    (A.orderForest d j t).charge k (Fin.last t) v ≤
      if v ∈ A.original (schedule j k (Fin.last t)) then 1 else 0 := by
  simp only [orderForest, charge, credit]
  split
  · split
    · split <;> norm_num
    · split
      · next h =>
        rw [if_pos (A.sub _ ((SimpleGraph.mem_neighborFinset ..).mpr h.1))]
      · split <;> norm_num
  · split <;> norm_num

/-- Only the original slots can be charged. Each slot occurs in at most
one inversion for each possible target color. -/
theorem order_k_count (k : Record S V C (t+1)) (x : V → C) :
    ∑ y ∈ A.orderTrees d j k x, (A.orderForest d j t).k k (Fin.last t) x y ≤
      (Fintype.card C : ℝ) ^ 2 := by
  let i := schedule j k (Fin.last t)
  let p := (A.orderForest d j t).charge k (Fin.last t)
  change (∑ y ∈ A.orderTrees d j k x, ∑ v ∈ changed univ x y, p v) ≤ _
  simp only [changed, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ v : V, if v ∈ A.original i then (Fintype.card C : ℝ) else 0 := by
      refine sum_le_sum fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard := Nat.cast_le (α := ℝ) |>.mpr (A.order_vertex_count d j k x v)
      have hslot : p v ≤ if v ∈ A.original i then 1 else 0 := A.order_charge_slot d j k v
      by_cases hv : v ∈ A.original i
      · rw [if_pos hv] at hslot ⊢
        exact (mul_le_of_le_one_right (by positivity) hslot).trans hcard
      · rw [if_neg hv] at hslot ⊢
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hslot
    _ ≤ _ := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.slack i).le) (by positivity)

end Endpoint.History.Frame
