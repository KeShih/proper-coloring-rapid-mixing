import Endpoint.PaletteFloorIncomingCollisionDefinitions
import Endpoint.LinkDefects

/-! # Counting ordered pairs of contacts carrying a color exactly twice -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Collision

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

def twin (v : V) (x : V → ℕ) (l w : V) : Prop :=
  l ≠ w ∧ x l = x w ∧ ∀ i ∈ G.neighborFinset v, x i = x l → i = l ∨ i = w

theorem twin_count (v : V) (x : V → ℕ) (hd : G.degree v ≤ q) :
    (∑ l ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset v,
      if twin G v x l w then (1 : ℝ) else 0) ≤
      2 * availCard G (unifList q) x v := by
  let N := G.neighborFinset v
  let D := Link.defects N (unifList q v) x
  have hD : D.card ≤ 2 * availCard G (unifList q) x v :=
    Link.neighbor_defects G (unifList q) x v (by simpa [unifList] using hd)
  have row (l : V) (hl : l ∈ N) :
      (∑ w ∈ N, if twin G v x l w then (1 : ℝ) else 0) ≤
        if l ∈ D then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rcases (N.filter (twin G v x l)).eq_empty_or_nonempty with h|⟨w,hw⟩
    · simp only [h, card_empty, Nat.cast_zero]
      split <;> norm_num
    obtain ⟨hw', hne, he, unique⟩ := mem_filter.mp hw
    have hbad : l ∈ D := mem_filter.mpr ⟨hl, .inr ⟨w,hw',hne.symm,he.symm⟩⟩
    have hs : N.filter (twin G v x l) ⊆ {w} := by
      intro j hj
      obtain ⟨hj', hjl, hjx, _⟩ := mem_filter.mp hj
      exact mem_singleton.mpr ((unique j hj' hjx.symm).resolve_left hjl.symm)
    rw [if_pos hbad]
    exact_mod_cast (card_le_card hs).trans_eq (card_singleton w)
  refine (sum_le_sum row).trans ?_
  have hfilter : N.filter (fun l => l ∈ D) = D :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hD

end Endpoint.PaletteFloor.Collision
