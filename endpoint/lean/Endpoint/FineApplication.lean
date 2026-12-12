import Endpoint.SweepFine

/-! # Physical block costs for the reindexed fine islands -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
open scoped Classical
namespace Endpoint.PaletteFloor.Joint

noncomputable section
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {I : Finset V} {t a : ℝ}
  (hJ : Joint G q t a I) (hdeg : ∀ v, G.degree v + 2 ≤ q)
  (ht : 0 < t) (ha : 0 < a) (ha' : a ≤ 1/2000)

local notation "F" => (fine hJ hdeg ht ha ha')

theorem fine_energy (hq : 1000 ≤ q) (f : (V → ℕ) → ℝ) :
    ∑ i, finE (Ω G (unifList q)) (fun y =>
      (f y - Order.project G (unifList q) ((F).Y i) f y) ^ 2) ≤
      blockC.{u} * q ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  let P := ofPartition t a I hJ.1 ha'
  obtain ⟨e,he⟩ := (boundary_of_partition hJ.1 hdeg hq ha').blocks
  let emb : Fin I.card ↪ Fin P.blocks := (index I).toEmbedding.trans e
  refine le_trans ?_ (blockError_bound P hdeg f)
  refine le_trans ?_ (island_vars_le (Y := (F).Y) P emb (fun i => he (index I i)) f)
  exact sum_le_sum fun i _ => (Order.project_variance G (unifList q) ((F).Y i) f).le

end
end Endpoint.PaletteFloor.Joint
