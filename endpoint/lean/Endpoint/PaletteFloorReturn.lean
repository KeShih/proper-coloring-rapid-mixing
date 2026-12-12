import Endpoint.PaletteFloorAttach
import Endpoint.PaletteFloorRepeat

/-! # The palette estimate from the incoming contact inequality -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
open scoped Classical
namespace Endpoint.PaletteFloor

noncomputable section
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {t a C b K κ : ℝ} {I : Finset V} {f : (V → ℕ) → ℝ}

local notation "T" => (partitionTotals G q I t a κ b f)
local notation "N" => ((Fintype.card V : ℝ) * Real.exp (-(b * t ^ 2 * q)))
local notation "D" => (finInner (Ω G (unifList q)) f (Lop G (unifList q) f))

theorem partition_floor (h : Parameters C a (3 + 2/a) b K κ)
    (hP : Partition G q t a I) (ha : 0 < a) (ha' : a ≤ 1 / 2000)
    (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (ht : 0 < t) (hta : t ≤ a/100)
    (hr : 4 ≤ b * t ^ 2 * q)
    (hf : finNormSq (Ω G (unifList q)) f = 1)
    (hin : (T).incoming ≤ 8 / 1000 * ((T).P + (T).Γ) + (T).Γ / 4 +
      C * (1 + K + 1 / (K * κ)) * (T).R + C * (q : ℝ) ^ 2 * blockError (ofPartition t a I hP ha') f) :
    lowPaletteMass G q (leftover G q t a I) f (b * t ^ 2 * q) ≤
      floorFactor.{u} C a K κ / t ^ 2 * (N + (q : ℝ) ^ 82 * D) := by
  have ht' : t ^ 2 ≤ 1 := by nlinarith [show t ≤ 1 by linarith]
  refine partition_floor_of_redraw h hP ha' hq hdeg ht ht' hr hf
    (partition_attach h hP ha ha' hq hdeg ht hta hr hf) hin ?_
  let Y := fun i : ↥I => island G q t a i.val
  let S := leftover G q t a I
  let S₁ := TwoHop.middle G q I t a
  have hg := boundary_of_partition hP hdeg hq ha'
  have hY : Pairwise fun i j => Disjoint (Y i) (Y j) :=
    fun i j hij => hP.disjoint _ i.property _ j.property (Subtype.val_injective.ne hij)
  have hS (i) : Disjoint S₁ (Y i) := by
    refine disjoint_left.mpr fun v hv hi => ?_
    have hs := hg.sub₁ hv
    rw [hg.outside] at hs
    exact (mem_compl.mp hs) (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  have hq' : 0 < q := by omega
  have hag : IsAggregator (aggregate G Y S₁ (range q).card κ) (244 * κ * a) := by
    rw [card_range]
    exact aggregate_isAggregator G Y S₁ (by exact_mod_cast hq') h.weight h.tilt
      h.contraction hY hS hg.row
  exact redraw_normalized (S := S) hag hY hdeg hq' hr h.base f

end
end Endpoint.PaletteFloor
