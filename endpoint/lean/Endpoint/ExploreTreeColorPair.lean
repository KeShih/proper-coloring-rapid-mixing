import Endpoint.ExploreTreeColoring

/-! # Two color classes as the discovery label of an island

Clipping a formal label to its island keeps every realized label intact.
For a nonnegative exponent the same operation can only reduce both the
full moment and the moment charged to a specified row.
-/

namespace Endpoint.Explore.BlockLayout

open Finset Real ColoringFiveQuarters

variable {V I : Type*} {q : ℕ}

/-- A color pair has at most two available labels at a singleton. -/
theorem card_colorPair (a b : Fin q) : ({a, b} : Finset (Fin q)).card ≤ 2 := by
  simpa using card_insert_le a ({b} : Finset (Fin q))

/-- Record the two labeled color classes on the island. -/
def labelPair (a b : Fin q) (Y : Finset V) (x : V → ℕ) : Finset V × Finset V :=
  (Y.filter fun v => x v = a.val, Y.filter fun v => x v = b.val)

variable [DecidableEq V]

/-- The user set is defined on the entire label alphabet, even when one
of the formal coordinates has rows outside the island. -/
def rowsPair (Y : Finset V) (z : Finset V × Finset V) : Finset V := Y ∩ (z.1 ∪ z.2)

theorem rowsPair_subset (Y : Finset V) (z : Finset V × Finset V) :
    rowsPair Y z ⊆ Y := inter_subset_left

theorem rowsPair_labelPair (a b : Fin q) (Y : Finset V) (x : V → ℕ) :
    rowsPair Y (labelPair a b Y x) =
      (labelPair a b Y x).1 ∪ (labelPair a b Y x).2 :=
  inter_eq_right.mpr (union_subset (filter_subset _ _) (filter_subset _ _))

variable [Fintype V]

theorem rowsPair_user [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : Fin q) (Y : I → Finset V) :
    ∀ x ∈ Ω G (unifList q), ∀ i v, v ∈ rowsPair (Y i) (labelPair a b (Y i) x) ↔
      v ∈ Y i ∧ naturalLabel q v x ∈ ({a, b} : Finset (Fin q)) := by
  intro x hx i v
  rw [rowsPair_labelPair]
  simp only [labelPair, mem_union, mem_filter, mem_insert, mem_singleton,
    Fin.ext_iff, naturalLabel_val G hx, and_or_left]

variable (Y : Finset V) (w : Finset V × Finset V → ℝ) {u : ℝ}

omit [Fintype V] in
private theorem weight_rowsPair_le (hw : ∀ z, 0 ≤ w z) (hu : 0 ≤ u)
    (z : Finset V × Finset V) :
    w z * exp (u * (rowsPair Y z).card) ≤ w z * exp (u * (z.1 ∪ z.2).card) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) hu)) (hw z)

theorem moment_rowsPair_le (hw : ∀ z, 0 ≤ w z) (hu : 0 ≤ u) :
    (∑ z, w z * exp (u * (rowsPair Y z).card)) ≤
      ∑ z, w z * exp (u * (z.1 ∪ z.2).card) :=
  sum_le_sum fun z _ => weight_rowsPair_le Y w hw hu z

theorem hit_rowsPair_le (hw : ∀ z, 0 ≤ w z) (hu : 0 ≤ u) (v : V) :
    hit w (rowsPair Y) u v ≤ hit w (fun z => z.1 ∪ z.2) u v := by
  unfold hit
  refine (sum_le_sum fun z _ => weight_rowsPair_le Y w hw hu z).trans ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => mul_nonneg (hw z) (exp_pos _).le
  exact fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,
    inter_subset_right (mem_filter.mp hz).2⟩


/-- Supply the unit-exponent row budget of `coloring_tail` directly
from the moment estimate on the union of the two classes. -/
theorem rowsPair_budget (islands : I → Finset V)
    (weights : I → Finset V × Finset V → ℝ) (hw : ∀ i z, 0 ≤ weights i z)
    {M : ℝ} (hh : ∀ i, ∀ v ∈ islands i,
      hit (weights i) (fun z => z.1 ∪ z.2) 1 v ≤ M / q) :
    ∀ i, ∀ v ∈ islands i, hit (weights i) (rowsPair (islands i)) 1 v ≤ M / q :=
  fun i v hv => (hit_rowsPair_le _ _ (hw i) zero_le_one v).trans (hh i v hv)

end Endpoint.Explore.BlockLayout
