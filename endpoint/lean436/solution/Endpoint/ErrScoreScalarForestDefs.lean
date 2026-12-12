import Endpoint.HistoryState
import Endpoint.Tree

/-! # Inversion edges and changed slots of a parent coloring -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (A : Frame V C)

/-- Both orientations of each legal inversion. -/
def scalarEdges : Finset (↥A.space × ↥A.space) :=
  univ.filter fun e => TreeFlip A.graph univ e.1.val e.2.val

lemma mem_scalarEdges {e : ↥A.space × ↥A.space} :
    e ∈ A.scalarEdges ↔ TreeFlip A.graph univ e.1.val e.2.val := by
  simp [scalarEdges]

lemma scalarEdges_swap {e : ↥A.space × ↥A.space} (h : e ∈ A.scalarEdges) :
    e.swap ∈ A.scalarEdges :=
  A.mem_scalarEdges.mpr (A.mem_scalarEdges.mp h).symm

def scalarSlots (i : V) (x y : ↥A.space) : ℝ :=
  ((changed (A.graph.neighborFinset i) x.val y.val).card : ℝ)

lemma scalarSlots_nonneg (i : V) (x y : ↥A.space) : 0 ≤ A.scalarSlots i x y :=
  Nat.cast_nonneg _

lemma scalarSlots_symm (i : V) (x y : ↥A.space) :
    A.scalarSlots i x y = A.scalarSlots i y x := by
  simp only [scalarSlots, changed]
  congr 2
  ext v
  simp only [mem_filter, ne_comm]

end Endpoint.History.Frame
end
