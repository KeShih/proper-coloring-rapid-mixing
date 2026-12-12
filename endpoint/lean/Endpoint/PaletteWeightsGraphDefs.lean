import Endpoint.PaletteFloorBoundary

/-! # The island boundary operator on a finite graph -/

open Finset
namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : I → Finset V) (S : Finset V)
    (q κ : ℝ) (b : V → ℝ) (u : I → ℝ)

/-- A singleton contributes its own weight, and an island contributes its common weight. -/
def parentWeight (v : V) : ℝ :=
  (if v ∈ S then b v else 0) + ∑ i, if v ∈ Y i then u i else 0

def incoming (i : I) (l : V) : ℝ :=
  (∑ v ∈ G.neighborFinset l \ Y i, parentWeight Y S b u v) / q

def width (i : I) : ℝ := (boundary G (Y i) : ℝ) / q

/-- The subsets allowed in the maximum for a single island. -/
def rowSets (i : I) : Finset (Finset V) :=
  (Y i).powerset.filter fun F => F.card ≤ ⌈60 * κ * width G Y q i⌉₊

omit [Fintype I] in
lemma rowSets_nonempty (i : I) : (rowSets G Y q κ i).Nonempty :=
  ⟨∅, by simp [rowSets]⟩

def aggregate (i : I) : ℝ :=
  if 1 ≤ κ * width G Y q i then
    4 / width G Y q i * (rowSets G Y q κ i).sup' (rowSets_nonempty G Y q κ i)
      (fun F => ∑ l ∈ F, incoming G Y S q b u i l)
  else 0

end
end Endpoint.PaletteFloor
