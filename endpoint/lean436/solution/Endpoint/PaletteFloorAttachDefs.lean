import Endpoint.PaletteFloorMean
import Endpoint.LinkDefects

/-! # Choices for a whole-class transposition at a large attachment -/

open Finset ColoringFiveQuarters
open scoped Classical
namespace Endpoint.PaletteFloor.Attach
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (Y : Finset V) (s : V) (x : V → ℕ)

def unique : Finset V :=
  (G.neighborFinset s ∩ Y) \ Link.defects (G.neighborFinset s) (range q) x

def target : Finset ℕ :=
  range q \ (avail G (unifList q) x s ∪ (G.neighborFinset s ∩ Y).image x)

def valid (p : V × ℕ) : Prop :=
  ∀ i ∈ Y, ∀ j ∈ G.neighborFinset i \ Y, (x i = x p.1 → x j ≠ p.2) ∧
    (x i = p.2 → x j ≠ x p.1)

def pairs : Finset (V × ℕ) :=
  (unique G q Y s x ×ˢ target G q Y s x).filter (valid G Y x)

def change (p : V × ℕ) (i : V) : ℕ :=
  if i ∈ Y then Equiv.swap (x p.1) p.2 (x i) else x i

def reversePairs : Finset (V × ℕ) :=
  Link.defects (G.neighborFinset s) (range q) x ×ˢ avail G (unifList q) x s

end
end Endpoint.PaletteFloor.Attach
