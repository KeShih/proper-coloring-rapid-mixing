import Endpoint.PaletteFloorTotals
import Endpoint.PaletteTwoHopPartition

/-! # Boundary data for the extracted island partition -/

open Finset ColoringFiveQuarters Endpoint.External Endpoint.Geometry
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {I : Finset V} {t a : ℝ}

def small (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (I : Finset V) (t a : ℝ) :=
  (weak G q t a I).filter fun s =>
    (TwoHop.outside G (leftover G q t a I) s : ℝ) < t ^ 2 * q / 100

private lemma cast_to_floor {m n : ℕ} {z : ℝ} (h : (m : ℝ) - n ≤ z) :
    m ≤ n + ⌊z⌋₊ := by
  by_cases hnm : n ≤ m
  · have hd : m - n ≤ ⌊z⌋₊ :=
      Nat.le_floor (by rwa [Nat.cast_sub hnm])
    omega
  omega

/-- The actual island board has integer defect at most the floor of the row tolerance. -/
theorem near_of_partition (hP : Partition G q t a I)
    (hdeg : ∀ v, G.degree v + 2 ≤ q) (hq : 1000 ≤ q) (ha : a ≤ 1 / 2000)
    {v : V} (hv : v ∈ I) :
    Near G (range q) (island G q t a v) ⌊2 * a * q⌋₊ := by
  let Y := island G q t a v
  obtain ⟨hl, hu, hrow⟩ := hP.rows v hv
  refine ⟨by simpa, ?_, ?_, ?_, ?_, by simpa⟩
  · rw [card_range]
    have hfl : ⌊2 * a * q⌋₊ ≤ q / 1000 := by
      by_cases h : 0 ≤ 2 * a * q
      · apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 1000)).mpr
        have : (⌊2 * a * q⌋₊ : ℝ) * 1000 ≤ q := by
          linarith only [Nat.floor_le h, mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg q)]
        exact_mod_cast this
      · simp [Nat.floor_of_nonpos (not_le.mp h).le]
    omega
  · rw [card_range]
    apply cast_to_floor
    unfold Geometry.size at hl
    linarith only [hl]
  · rw [card_range]
    apply cast_to_floor
    unfold Geometry.size at hu
    linarith only [hu]
  · intro i
    have hc := Link.induced_degree G Y i
    have hsum := card_inter_add_card_sdiff (G.neighborFinset i.val) Y
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum
    have he : (G.induce (Y : Set V)).degree i = (G.neighborFinset i.val ∩ Y).card :=
      Nat.add_right_cancel (hc.trans hsum.symm)
    change Y.card ≤ (G.induce (Y : Set V)).degree i + 1 + _
    rw [he]
    apply cast_to_floor
    have hx : (Y.card : ℝ) - 1 - (G.neighborFinset i.val ∩ Y).card ≤ 2 * a * q :=
      (hrow i.val i.property).1
    push_cast
    linarith only [hx]

theorem leftover_eq_compl :
    leftover G q t a I = (univ.biUnion fun i : ↥I => island G q t a i.val)ᶜ := by
  ext s
  simp [mem_leftover]

/-- The singleton classes and the island rows of the same partition meet all
the geometric hypotheses of the contact estimates. -/
theorem boundary_of_partition (hP : Partition G q t a I)
    (hdeg : ∀ v, G.degree v + 2 ≤ q) (hq : 1000 ≤ q) (ha : a ≤ 1 / 2000) :
    BoundaryData (ofPartition t a I hP ha) (fun i : ↥I => island G q t a i.val)
      (leftover G q t a I) (small G q I t a) (TwoHop.middle G q I t a)
      (TwoHop.large G q I t a) a (t ^ 2) (3 + 2 / a) ⌊2 * a * q⌋₊ := by
  have hrow (A : Finset V) (v : V) :
      ((G.neighborFinset v \ A).card : ℝ) = degreeIn G Aᶜ v := by
    rw [degreeIn, Geometry.size, sdiff_eq_inter_compl]
  have hcount (s : V) : TwoHop.outside G (leftover G q t a I) s =
      (G.neighborFinset s ∩ univ.biUnion fun i : ↥I => island G q t a i.val).card := by
    rw [TwoHop.outside, leftover_eq_compl, sdiff_eq_inter_compl, compl_compl]
  refine ⟨?_, (fun i => near_of_partition hP hdeg hq ha i.property), ?_, ?_,
    leftover_eq_compl, ?_, ?_, ?_, ?_, ?_⟩
  · let e := Fintype.equivFin (↥I ⊕ ↥(leftover G q t a I))
    refine ⟨⟨fun i => e (Sum.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩, ?_⟩
    intro i
    change island G q t a i.val =
      islandPart (G := G) (q := q) t a I (e.symm (e (Sum.inl i)))
    rw [Equiv.symm_apply_apply]
    rfl
  · intro i l hl
    rw [hrow]
    exact (((hP.rows i.val i.property).2.2 l hl).2)
  · intro i
    simp only [boundary, Nat.cast_sum, hrow]
    exact hP.boundary i.val i.property
  · intro s hs
    by_cases hw : s ∈ weak G q t a I
    · apply mem_union_left
      rcases lt_or_ge (TwoHop.outside G (leftover G q t a I) s : ℝ)
          (t ^ 2 * q / 100) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw, h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hs, hw⟩)
  · exact fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).1
  · exact fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).1
  · intro s hs
    rw [← hcount]
    exact (mem_filter.mp hs).2.le
  · intro s hs
    rw [← hcount]
    have : t ^ 2 * q / 100 ≤ (TwoHop.outside G (leftover G q t a I) s : ℝ) :=
      (mem_filter.mp hs).2
    linarith only [this]

end
end Endpoint.PaletteFloor
