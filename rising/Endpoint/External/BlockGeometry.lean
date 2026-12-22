import Endpoint.External.BlockDefs

/-! # Blocks from the nested island partition

`Endpoint.Geometry.Partition G q t a I` provides disjoint islands
`island G q t a v` (`v ∈ I`) with `(1 - 2a) q ≤ |Y| ≤ (1 + 2a) q` and at
most `2 a q` non-neighbours per site, and the leftover sites outside all
islands. For `a ≤ 1/2000` the islands are dense blocks; together with the
leftover singletons they form a block partition covering every site.
The index type `I ⊕ leftover` is enumerated by `Fin`.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}

/-- The row conditions of `Geometry.Partition` with `a ≤ 1/2000` give a dense block. -/
theorem dense_of_rows {a : ℝ} (ha : a ≤ 1 / 2000) {Y : Finset W}
    (h1 : (1 - 2 * a) * q ≤ Geometry.size Y) (h2 : Geometry.size Y ≤ (1 + 2 * a) * q)
    (h3 : ∀ x ∈ Y, Geometry.size Y - 1 - Geometry.degreeIn G Y x ≤ 2 * a * q) :
    DenseBlock G q Y := by
  unfold DenseBlock
  simp only [Geometry.size, Geometry.degreeIn] at h1 h2 h3
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm : 0 ≤ (1 / 2000 - a) * (q : ℝ) := mul_nonneg (by linarith) hq
  refine ⟨?_, ?_, ?_⟩
  · have : (999 : ℝ) * q ≤ 1000 * Y.card := by nlinarith
    exact_mod_cast this
  · have : (1000 : ℝ) * Y.card ≤ 1001 * q := by nlinarith
    exact_mod_cast this
  · intro v hv
    have h := h3 v hv
    set d := (G.neighborFinset v ∩ Y).card with hd
    rcases Nat.lt_or_ge Y.card (1 + d) with hlt | hge
    · have : Y.card - 1 - d = 0 := by omega
      rw [this]
      simp
    · have hc : ((Y.card - 1 - d : ℕ) : ℝ) = (Y.card : ℝ) - 1 - d := by
        rw [Nat.sub_sub, Nat.cast_sub hge]
        push_cast
        ring
      have : (1000 : ℝ) * ((Y.card - 1 - d : ℕ) : ℝ) ≤ q := by
        rw [hc]
        nlinarith
      exact_mod_cast this

/-- Island and leftover-singleton blocks, indexed by `I ⊕ leftover`. -/
noncomputable def islandPart (t a : ℝ) (I : Finset W) :
    ↥I ⊕ ↥(Geometry.leftover G q t a I) → Finset W
  | Sum.inl v => Geometry.island G q t a v
  | Sum.inr x => {x.val}

private theorem geo_islandPart_disjoint {t a : ℝ} {I : Finset W}
    (hP : Geometry.Partition G q t a I)
    (u u' : ↥I ⊕ ↥(Geometry.leftover G q t a I)) (hne : u ≠ u') :
    Disjoint (islandPart (G := G) (q := q) t a I u) (islandPart (G := G) (q := q) t a I u') := by
  rcases u with v | x <;> rcases u' with w | y
  · refine hP.disjoint v v.2 w w.2 (fun h => hne ?_)
    rw [Subtype.ext h]
  · simp only [islandPart]
    rw [Finset.disjoint_singleton_right]
    exact (Geometry.mem_leftover.mp y.2) v v.2
  · simp only [islandPart]
    rw [Finset.disjoint_singleton_left]
    exact (Geometry.mem_leftover.mp x.2) w w.2
  · simp only [islandPart]
    rw [Finset.disjoint_singleton]
    intro h
    exact hne (by rw [Subtype.ext h])

private theorem geo_islandPart_shape {t a : ℝ} {I : Finset W}
    (hP : Geometry.Partition G q t a I) (ha : a ≤ 1 / 2000)
    (u : ↥I ⊕ ↥(Geometry.leftover G q t a I)) :
    (∃ v, islandPart (G := G) (q := q) t a I u = {v}) ∨
      DenseBlock G q (islandPart (G := G) (q := q) t a I u) := by
  rcases u with v | x
  · right
    obtain ⟨h1, h2, h3⟩ := hP.rows v v.2
    exact dense_of_rows ha h1 h2 (fun x hx => (h3 x hx).1)
  · left
    exact ⟨x.val, rfl⟩

/-- The block partition given by the islands of `I` at threshold `a` and the
leftover singletons. -/
noncomputable def ofPartition (t a : ℝ) (I : Finset W) (hP : Geometry.Partition G q t a I)
    (ha : a ≤ 1 / 2000) : BlockPartition G q where
  blocks := Fintype.card (↥I ⊕ ↥(Geometry.leftover G q t a I))
  part b := islandPart (G := G) (q := q) t a I ((Fintype.equivFin _).symm b)
  disjoint := by
    intro b b' hne
    exact geo_islandPart_disjoint hP _ _ (fun h => hne ((Fintype.equivFin _).symm.injective h))
  shape := by
    intro b
    exact geo_islandPart_shape hP ha _

/-- Every block is an island of a representative or a leftover singleton. -/
theorem ofPartition_part {t a : ℝ} {I : Finset W} (hP : Geometry.Partition G q t a I)
    (ha : a ≤ 1 / 2000) (b : Fin (ofPartition t a I hP ha).blocks) :
    (∃ v ∈ I, (ofPartition t a I hP ha).part b = Geometry.island G q t a v) ∨
      ∃ x ∈ Geometry.leftover G q t a I, (ofPartition t a I hP ha).part b = {x} := by
  show (∃ v ∈ I, islandPart (G := G) (q := q) t a I ((Fintype.equivFin _).symm b) =
      Geometry.island G q t a v) ∨
    ∃ x ∈ Geometry.leftover G q t a I,
      islandPart (G := G) (q := q) t a I ((Fintype.equivFin _).symm b) = {x}
  rcases (Fintype.equivFin _).symm b with v | x
  · exact Or.inl ⟨v.val, v.2, rfl⟩
  · exact Or.inr ⟨x.val, x.2, rfl⟩

/-- The blocks cover every site. -/
theorem ofPartition_cover {t a : ℝ} {I : Finset W} (hP : Geometry.Partition G q t a I)
    (ha : a ≤ 1 / 2000) (v : W) : ∃ b, v ∈ (ofPartition t a I hP ha).part b := by
  by_cases h : ∃ w ∈ I, v ∈ Geometry.island G q t a w
  · obtain ⟨w, hw, hv⟩ := h
    refine ⟨Fintype.equivFin (↥I ⊕ ↥(Geometry.leftover G q t a I)) (Sum.inl ⟨w, hw⟩), ?_⟩
    show v ∈ islandPart (G := G) (q := q) t a I ((Fintype.equivFin _).symm
      (Fintype.equivFin _ (Sum.inl ⟨w, hw⟩)))
    rw [Equiv.symm_apply_apply]
    exact hv
  · push Not at h
    have hl : v ∈ Geometry.leftover G q t a I := Geometry.mem_leftover.mpr h
    refine ⟨Fintype.equivFin (↥I ⊕ ↥(Geometry.leftover G q t a I)) (Sum.inr ⟨v, hl⟩), ?_⟩
    show v ∈ islandPart (G := G) (q := q) t a I ((Fintype.equivFin _).symm
      (Fintype.equivFin _ (Sum.inr ⟨v, hl⟩)))
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_singleton_self v

/-- Every island of a representative is a block. -/
theorem ofPartition_island {t a : ℝ} {I : Finset W} (hP : Geometry.Partition G q t a I)
    (ha : a ≤ 1 / 2000) {v : W} (hv : v ∈ I) :
    ∃ b, (ofPartition t a I hP ha).part b = Geometry.island G q t a v := by
  refine ⟨Fintype.equivFin (↥I ⊕ ↥(Geometry.leftover G q t a I)) (Sum.inl ⟨v, hv⟩), ?_⟩
  show islandPart (G := G) (q := q) t a I ((Fintype.equivFin _).symm
    (Fintype.equivFin _ (Sum.inl ⟨v, hv⟩))) = Geometry.island G q t a v
  rw [Equiv.symm_apply_apply]
  rfl

end Endpoint.External
