import Endpoint.TerminalForest
import Endpoint.PinLawLists
import Endpoint.PinLawProfile

/-! # Terminal inversions after a reveal and observed pins -/

open Finset ColoringFiveQuarters Endpoint.TerminalForest
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype S] [DecidableEq S] {q n : ℕ}
  (A : Frame V (Fin q)) (d : Fin q) (j : S ↪ V)

local notation "X" => (V → Fin q)
local notation "Y" => (PinLaw.Pin V (Fin q))
local notation "H" => (Record S V (Fin q) n)

/-- An impossible observation has empty space. Assign empty lists in this
case, so that the curvature construction never chooses a base coloring. -/
def pinLists (h : H) (y : Y) : V → Finset (Fin q) :=
  if (A.pinSpace d j h y).Nonempty then
    PinLaw.lists (A.endFrame d j h).palette y
  else fun _ => ∅

omit [Fintype S] [DecidableEq S] [Nonempty V] in
theorem pinLists_admissible (h : H) (y : Y) (hp : A.FixedPins)
    (hmargin : ∀ i, (A.original i).card + 2 ≤ Fintype.card (Fin q)) :
    TruePin.Admissible (A.endFrame d j h).graph (A.pinLists d j h y) := by
  unfold pinLists
  split
  · exact PinLaw.admissible (A.finish_lists d hp hmargin (schedule j h) h.2) y
  · exact fun i => Or.inl (by simp)

omit [Fintype S] [DecidableEq S] in
theorem pinLists_space (h : H) (y : Y) :
    A.pinSpace d j h y = Ω (A.endFrame d j h).graph (A.pinLists d j h y) := by
  unfold pinLists
  split
  · rename_i hs
    exact PinLaw.space_eq hs
  · rename_i hs
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [not_nonempty_iff_eq_empty.mp hs]
    symm
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      notMem_empty _ (((mem_Ω_iff ..).mp hx).1 v)

/-- The graph, list assignment and encoding used by every terminal edge. -/
def pinModel {G : SimpleGraph V} [DecidableRel G.Adj] {f : (V → ℕ) → ℝ}
    {p : RevealProfile (Record S V (Fin q) n)} {k₀ : ℕ} (t : TerminalLaw G q f p k₀)
    (pinCode : Y ≃ Fin t.pins) (labelCode : X ≃ Fin t.labels)
    (hp : A.FixedPins) (hmargin : ∀ i, (A.original i).card + 2 ≤ Fintype.card (Fin q))
    (he : ∀ z, t.space z =
      (A.pinSpace d j z.1 (pinCode.symm z.2)).map labelCode.toEmbedding) :
    Model t where
  encode := labelCode
  graph z := (A.endFrame d j z.1).graph
  lists z := A.pinLists d j z.1 (pinCode.symm z.2)
  admissible z := by
    have ha := A.pinLists_admissible d j z.1 (pinCode.symm z.2) hp hmargin
    convert ha using 1
  space z := by
    rw [he, pinLists_space]
    congr 2

end Endpoint.History.Frame
