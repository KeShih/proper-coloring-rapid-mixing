import Endpoint.External.BlockTerminal
import Endpoint.InductionReduction
import Endpoint.Concrete

/-! # Covering partitions, both island scales, and the curvature inputs

* `BlockPartition.Covers`: every site lies in a block. For a covering
  partition every single-site move keeps the mean of the block containing
  the moved site (`exists_block_move`), which is the `move` condition of
  `Routing.Paths` for the block means.
* `nested_blocks_scales`: one choice of representatives from
  `Geometry.nested_islands` gives covering block partitions at both
  thresholds `a ≤ b ≤ 1/2000`, keeps every conclusion of `nested_islands`,
  and satisfies the block comparison at both scales.
* The block field from the multigraph induction step and from the
  canonical curvature input (`terminal_block_multi`,
  `terminal_block_canonical`).
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The blocks cover every site. -/
def BlockPartition.Covers (P : BlockPartition G q) : Prop := ∀ v, ∃ b, v ∈ P.part b

/-- A move at a site of block `b` keeps the mean of block `b`. -/
theorem blockMean_single (P : BlockPartition G q) (f : (W → ℕ) → ℝ) {b : Fin P.blocks}
    {v : W} (hv : v ∈ P.part b) {x y : ↥(Ω G (unifList q))}
    (h : ∀ w, w ≠ v → x.val w = y.val w) : blockMean P f b x = blockMean P f b y := by
  exact blockMean_eq P f b fun w hw => h w fun e => hw (e ▸ hv)

/-- For a covering partition every site has a block whose mean is kept by
all moves at that site. -/
theorem exists_block_move (P : BlockPartition G q) (hc : P.Covers) (f : (W → ℕ) → ℝ)
    (v : W) : ∃ b, ∀ x y : ↥(Ω G (unifList q)), (∀ w, w ≠ v → x.val w = y.val w) →
      blockMean P f b x = blockMean P f b y := by
  obtain ⟨b, hb⟩ := hc v
  exact ⟨b, fun x y h => blockMean_single P f hb h⟩

theorem ofPartition_covers {t a : ℝ} {I : Finset W} (hP : Geometry.Partition G q t a I)
    (ha : a ≤ 1 / 2000) : (ofPartition t a I hP ha).Covers := by
  exact ofPartition_cover hP ha

/-- Both scales of `Geometry.nested_islands`, with all of its conclusions,
covering block partitions at both thresholds, and the block comparison at
both scales. -/
theorem nested_blocks_scales (hdeg : ∀ v, G.degree v + 2 ≤ q) (hq : 0 < q)
    (hT : TreeBound G (unifList q)) {t a b : ℝ} (ht : 0 < t) (hta : t ≤ a / 100)
    (hab : a ≤ b) (ha : a ≤ 1 / 2000) (hb : b ≤ 1 / 2000) :
    ∃ I : Finset W, ∃ hPa : Geometry.Partition G q t a I,
      ∃ hPb : Geometry.Partition G q t b I,
      (∀ v ∈ I, Geometry.island G q t a v ⊆ Geometry.island G q t b v) ∧
      Geometry.leftover G q t b I ⊆ Geometry.leftover G q t a I ∧
      Geometry.weak G q t a I ⊆ Geometry.leftover G q t b I ∧
      (∀ v ∈ I, Geometry.edges G (Geometry.island G q t a v) (Geometry.weak G q t a I) ≤
        5 * t ^ 2 * (q : ℝ) ^ 2) ∧
      (ofPartition t a I hPa ha).Covers ∧ (ofPartition t b I hPb hb).Covers ∧
      ∀ f : (W → ℕ) → ℝ,
        (∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
            Routing.departure (fun y : ↥(Ω G (unifList q)) => f y)
              (blockMean (ofPartition t a I hPa ha) f) x ≤
          blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) ∧
        (∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
            Routing.departure (fun y : ↥(Ω G (unifList q)) => f y)
              (blockMean (ofPartition t b I hPb hb) f) x ≤
          blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f)) := by
  obtain ⟨I, hPa, hPb, hsub, hleft, hweak, hedge⟩ :=
    Geometry.nested_islands (G := G) (k := q) hdeg hq ht hta hab (by linarith)
  exact ⟨I, hPa, hPb, hsub, hleft, hweak, hedge, ofPartition_cover hPa ha,
    ofPartition_cover hPb hb, fun f =>
      ⟨block_bound_islands hdeg hT hPa ha f, block_bound_islands hdeg hT hPb hb f⟩⟩

/-- The block field from the multigraph induction step. -/
theorem terminal_block_multi [Nonempty W] (h : Endpoint.Multi.InductionStep.{u})
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  exact terminal_block_walsh h.canonical.walsh P hdeg f

/-- The block field from the canonical curvature input. -/
theorem terminal_block_canonical [Nonempty W] (h : Endpoint.CanonicalCurvature.{u})
    (P : BlockPartition G q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (f : (W → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  exact terminal_block_walsh h.walsh P hdeg f

end Endpoint.External
