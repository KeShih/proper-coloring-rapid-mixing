import Endpoint.PaletteTwoHopFlow

/-! # Common-color redraws at two contacts -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Collision

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

local notation "L" => (unifList q : V → Finset ℕ)
local notation "X" => (Ω G L)

def pairMass (v : V) (x : V → ℕ) (l w : V) : ℝ :=
  ∑ c ∈ avail G L x l, ∑ d ∈ avail G L x w,
    if c = d ∧ c ∈ avail G L x v then pInv G L x l * pInv G L x w else 0

end
end Endpoint.PaletteFloor.Collision
