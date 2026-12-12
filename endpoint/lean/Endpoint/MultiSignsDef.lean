import Endpoint.Identify
import Endpoint.MultiProject

/-! # Labelled Walsh coordinates for the contraction inequality -/

open Finset Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi.Signs

noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq V]

/-- The labels of all coordinates marked by a mask, including the empty mask. -/
def marks (n : I → Finset V) (t : I → Bool) : Finset (Finset V) :=
  (univ.filter fun i => t i = true).image n

@[simp] theorem mem_marks (n : I → Finset V) (t : I → Bool) (d : Finset V) :
    d ∈ marks n t ↔ ∃ i, t i = true ∧ n i = d := by
  simp [marks]

def rate (w : V → ℝ) (n : I → Finset V) (t : I → Bool) : ℝ :=
  factor w (marks n t)

def selectedRate (w : V → ℝ) (x : V) (F : Finset (Finset V)) : ℝ :=
  if x ∈ chooseMin w F then factor w F else 0

def winner (w : V → ℝ) (n : I → Finset V) (x : V) (t : I → Bool) : ℝ :=
  selectedRate w x (marks n t)

end

end Endpoint.Multi.Signs
