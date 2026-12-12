import Endpoint.HistoryCovBounds

/-! # The categorical eight-term score in the reveal recurrence -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw JointReport Masks

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] {t : ℕ}
    (A : Frame V C) (d : C) (j : S ↪ V) (good : Record S V C t → Prop)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1 / 8) (c₁ : ℝ)
    (center : A.Chosen d j good → ℝ)
    (reg : A.Chosen d j good → (V → Option C) → Bool)

def eightDraws : A.Draws d j good (V → Tag) where
  ρ := ρ
  hρ := hρ
  small := by linarith
  D w := categorical ((A.endFrame d j w.val.1).original (j w.val.2.val)) hρ.le hs
  center := center
  reg := reg
  Z w x z :=
    let b := A.endFrame d j w.val.1
    let i := j w.val.2.val
    let D := categorical (b.original i) hρ.le hs
    max (total (D.U x (b.graph.neighborFinset i) z) 8) (c₁ * Fintype.card C / 2)
  n := 8

omit [Fintype S] [DecidableEq S] in
theorem eight_disjoint : (A.eightDraws d j good hρ hs c₁ center reg).DisjointReads := by
  intro w
  let b := A.endFrame d j w.val.1
  let i := j w.val.2.val
  let D := categorical (b.original i) hρ.le hs
  exact ⟨categorical_separated (b.original i) hρ.le hs,
    D.reads_max (C := C) (b.graph.neighborFinset i) 8 (c₁ * Fintype.card C / 2)⟩

/-- The covariance identity, selected loss, and the bound on Q all use
the categorical score supported on the marked extensions. -/
theorem eight_score_bounds (f : (V → C) → ℝ) {a E : ℝ} {q K : ℕ}
    (ht : t < Fintype.card S)
    (hg : good = fun h => Small A.graph j (a * q) (selected h.1))
    (hc : (A.eightDraws d j good hρ hs c₁ center reg).Budget K)
    (hL : (A.eightDraws d j good hρ hs c₁ center reg).TreeBudget f K)
    (he : avg (A.parentWeight d j good) (fun w =>
        ((A.eightDraws d j good hρ hs c₁ center reg).raw f w).error) ≤
      K * (Fintype.card S : ℝ) * (A.varianceSeq d j f (t+1) / (t + 1 : ℝ) + E)) :
    Nonempty (A.ScoreBounds d j f ht a E q K) :=
  ⟨(A.eightDraws d j good hρ hs c₁ center reg).toScoreBounds f ht hg
    (A.eight_disjoint d j good hρ hs c₁ center reg) hc hL he⟩

end Endpoint.History.Frame
end
