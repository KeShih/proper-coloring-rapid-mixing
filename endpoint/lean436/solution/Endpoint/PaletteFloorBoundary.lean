import ColoringFiveQuarters.Defs

/-! # The total edge boundary of an island -/

open Finset

namespace Endpoint.PaletteFloor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each edge from the island to its exterior is counted once. -/
def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) : ℕ :=
  ∑ i ∈ Y, ((G.neighborFinset i) \ Y).card

end Endpoint.PaletteFloor
