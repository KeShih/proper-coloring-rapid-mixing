import Endpoint.PaletteFloorRare
import Endpoint.PaletteWeightsPhi

/-! # The three row exceptions in the boundary argument -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.Release

namespace Endpoint.PaletteFloor
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (Y : Finset V)

def discard (c c₂ : ℕ) (l : Y) (x : V → C) : Prop :=
  lowVacancies G P Y x ∨
    (((4 * c + 38 : ℕ) : ℝ) *
      (vacancies P (exteriorList G P Y x) (fun i : Y => x i.val)).card < islandMean G P Y x) ∨
    c₂ < (univ.filter fun i : Y => x i.val = x l.val).card

instance (c c₂ : ℕ) (l : Y) (x : V → C) : Decidable (discard G P Y c c₂ l x) := by
  unfold discard
  infer_instance

end
end Endpoint.PaletteFloor
