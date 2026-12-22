import Endpoint.PaletteWeightsGraphDefs

/-! # Passing weight comparisons through an island boundary -/

open Finset

namespace Endpoint.PaletteFloor

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I → Finset V) (S : Finset V)
    {q η t d : ℝ} {b b' : V → ℝ} {u u' : I → ℝ}

omit [Fintype V] in
theorem parentWeight_compare (hb : ∀ v, b v ≤ t * b' v) (hu : ∀ i, u i ≤ t * u' i)
    (v : V) : parentWeight Y S b u v ≤ t * parentWeight Y S b' u' v := by
  unfold parentWeight
  rw [mul_add, mul_sum]
  apply add_le_add
  · split
    · exact hb v
    · simp
  · apply sum_le_sum
    intro i _
    split
    · exact hu i
    · simp

theorem incoming_compare (hq : 0 < q) (hb : ∀ v, b v ≤ t * b' v)
    (hu : ∀ i, u i ≤ t * u' i) (i : I) (l : V) :
    incoming G Y S q b u i l ≤ t * incoming G Y S q b' u' i l := by
  unfold incoming
  rw [← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun v _ => parentWeight_compare Y S hb hu v) hq.le

omit [Fintype V] in
theorem parentWeight_nonneg (hb : ∀ v, 0 ≤ b v) (hu : ∀ i, 0 ≤ u i)
    (v : V) : 0 ≤ parentWeight Y S b u v := by
  exact add_nonneg (ite_nonneg (hb v) le_rfl)
    (sum_nonneg fun i _ => ite_nonneg (hu i) le_rfl)

theorem incoming_nonneg (hq : 0 < q) (hb : ∀ v, 0 ≤ b v) (hu : ∀ i, 0 ≤ u i)
    (i : I) (l : V) : 0 ≤ incoming G Y S q b u i l :=
  div_nonneg (sum_nonneg fun v _ => parentWeight_nonneg Y S hb hu v) hq.le

omit [Fintype V] in
theorem parentWeight_mem (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hS : ∀ i, Disjoint S (Y i)) (b : V → ℝ) (u : I → ℝ) {i : I} {v : V} (hv : v ∈ Y i) :
    parentWeight Y S b u v = u i := by
  unfold parentWeight
  rw [if_neg (fun h => disjoint_left.mp (hS i) h hv), zero_add, sum_eq_single_of_mem i (mem_univ i),
    if_pos hv]
  exact fun j _ hj => if_neg (fun h => disjoint_left.mp (hY hj) h hv)

omit [Fintype V] in
theorem parentWeight_affine (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hS : ∀ i, Disjoint S (Y i)) (hd : 0 ≤ d)
    (hb : ∀ v, b v ≤ t * b' v + d) (hu : ∀ i, u i ≤ t * u' i + d)
    (v : V) : parentWeight Y S b u v ≤ t * parentWeight Y S b' u' v + d := by
  by_cases h : ∃ i, v ∈ Y i
  · obtain ⟨i, hi⟩ := h
    rw [parentWeight_mem Y S hY hS b u hi, parentWeight_mem Y S hY hS b' u' hi]
    exact hu i
  · push Not at h
    by_cases hs : v ∈ S
    · simpa [parentWeight, hs, h] using hb v
    · simpa [parentWeight, hs, h] using hd

theorem incoming_affine (hq : 0 < q) (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hS : ∀ i, Disjoint S (Y i)) (hd : 0 ≤ d)
    (hb : ∀ v, b v ≤ t * b' v + d) (hu : ∀ i, u i ≤ t * u' i + d)
    (i : I) (l : V) (hdeg : ((G.neighborFinset l \ Y i).card : ℝ) ≤ η * q) :
    incoming G Y S q b u i l ≤ t * incoming G Y S q b' u' i l + η * d := by
  unfold incoming
  rw [← mul_div_assoc, div_add' _ _ _ hq.ne', mul_sum]
  apply div_le_div_of_nonneg_right _ hq.le
  refine (sum_le_sum (s := G.neighborFinset l \ Y i) fun v _ =>
    parentWeight_affine Y S hY hS hd hb hu v).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_right hdeg hd).trans_eq (by ring)

end Endpoint.PaletteFloor
