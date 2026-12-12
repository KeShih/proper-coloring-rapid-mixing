import Endpoint.PaletteFloorParameters
import Endpoint.PaletteFloorGeometry

/-! # The low-palette event at an extracted partition -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
open scoped Classical

namespace Endpoint.PaletteFloor

noncomputable section
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {t a C b K κ : ℝ} {I : Finset V} {f : (V → ℕ) → ℝ}

def partitionTotals (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (I : Finset V)
    (t a κ b : ℝ) (f : (V → ℕ) → ℝ) : Totals :=
  graphTotals G q (fun i : ↥I => island G q t a i)
    (leftover G q t a I) (TwoHop.middle G q I t a) (TwoHop.large G q I t a)
    κ b (t^2) f

local notation "x" => (partitionTotals G q I t a κ b f)
local notation "N" => ((Fintype.card V : ℝ) * Real.exp (-(b * t ^ 2 * q)))
local notation "D" => (finInner (Ω G (unifList q)) f (Lop G (unifList q) f))

theorem partition_floor_of_redraw (h : Parameters C a (3 + 2/a) b K κ)
    (hP : Partition G q t a I) (ha : a ≤ 1 / 2000)
    (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q) (ht : 0 < t) (ht' : t ^ 2 ≤ 1)
    (hr : 4 ≤ b * t ^ 2 * q)
    (hf : finNormSq (Ω G (unifList q)) f = 1)
    (hattach : (x).Φ₂ ≤ C * (N + (q : ℝ) ^ 2 * blockError (ofPartition t a I hP ha) f))
    (hin : (x).incoming ≤ 8 / 1000 * ((x).P + (x).Γ) + (x).Γ / 4 +
      C * (1 + K + 1 / (K * κ)) * (x).R + C * (q : ℝ) ^ 2 * blockError (ofPartition t a I hP ha) f)
    (hredraw : (x).redraw ≤ C * (x).R + C * D) :
    lowPaletteMass G q (leftover G q t a I) f (b * t ^ 2 * q) ≤
      floorFactor.{u} C a K κ / t ^ 2 * (N + (q : ℝ) ^ 82 * D) := by
  have hg := boundary_of_partition hP hdeg hq ha
  have hq' : 0 < q := by omega
  have hχ : 0 < t^2 := by positivity
  refine h.floor hq' hdeg hχ (ofPartition t a I hP ha) x rfl ?_
  refine graph_estimates hg hq' (fun i => by have := hdeg i; omega) h.threshold
    (by linarith [h.small]) hχ h.edge h.weight h.tilt h.contraction h.high hf ?_
  exact ⟨hattach, path_bound hg hq' hdeg (fun s hs => (hP.sparse s hs).le)
    (by linarith) h.small hχ ht' hf h.base, hin, hredraw⟩

end
end Endpoint.PaletteFloor
