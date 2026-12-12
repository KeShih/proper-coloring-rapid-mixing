import Endpoint.ErrScoreScalarForestBound
import Endpoint.ErrScoreScalarForestCount
import Endpoint.HistoryCovFamily
import Endpoint.OrderCurvature

/-! # The variance of the clipped center in the actual parent law -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Masks
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}

lemma slots_scalar_eq (A : Frame V C) (i : V) {x y : ↥A.space}
    (h : A.scalarSlots i x y = 0) :
    slots (A.memo i) A.graph i x.val = slots (A.memo i) A.graph i y.val := by
  have he : changed (A.graph.neighborFinset i) x.val y.val = ∅ := by
    simpa only [scalarSlots, Nat.cast_eq_zero, card_eq_zero] using h
  funext v
  by_cases hv : A.graph.Adj i v
  · have hv' : x.val v = y.val v := by
      by_contra hn
      have hm : v ∈ changed (A.graph.neighborFinset i) x.val y.val :=
        mem_filter.mpr ⟨by simpa using hv,hn⟩
      rw [he] at hm
      exact notMem_empty _ hm
    simp [slots, hv,hv']
  simp [slots,hv]

namespace Draws

variable {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ) (w : A.Chosen d j good)

omit [Fintype S] [DecidableEq S] in
lemma raw_uniform (x : ↥(A.endFrame d j w.val.1).space) :
    (P.raw f w).μ x = 1 / (Fintype.card ↥(A.endFrame d j w.val.1).space : ℝ) := by
  rw [Fintype.card_coe]
  rfl

omit [Fintype S] [DecidableEq S] in
lemma meanRestricted_local (x y : ↥(A.endFrame d j w.val.1).space)
    (he : (A.endFrame d j w.val.1).scalarSlots (j w.val.2.val) x y = 0) :
    (P.raw f w).meanRestricted x = (P.raw f w).meanRestricted y := by
  let B := A.endFrame d j w.val.1
  let i := j w.val.2.val
  have hh := B.slots_scalar_eq i he
  have ht : (P.raw f w).t x = (P.raw f w).t y := by
    exact congrArg (fun z => JointReport.ratio z (B.graph.neighborFinset i)
      (B.original i) P.ρ) hh
  have hp : (P.raw f w).p x = (P.raw f w).p y := by
    funext z
    change chance (B.original i) (B.memo i) B.graph B.palette i z x.val =
      chance (B.original i) (B.memo i) B.graph B.palette i z y.val
    simp only [chance_eq,availCard,avail_eq _ _ _ _ _ (B.sub i) (B.legal i w.property.2.2),hh]
  unfold Parent.meanRestricted
  rw [hp,ht]

omit [Fintype S] [DecidableEq S] in
theorem scalar_variance (hp : A.FixedPins)
    (hmargin : ∀ v, (A.original v).card + 2 ≤ Fintype.card C)
    (χ : ↥(A.endFrame d j w.val.1).space → ℝ)
    (hlocal : ∀ x y, (A.endFrame d j w.val.1).scalarSlots (j w.val.2.val) x y = 0 →
      (P.raw f w).clipped χ x = (P.raw f w).clipped χ y) :
    (P.raw f w).centeredVar χ ≤
      (∑ e ∈ (A.endFrame d j w.val.1).scalarEdges,
        ((P.raw f w).clipped χ e.1 - (P.raw f w).clipped χ e.2)^2 /
          (A.endFrame d j w.val.1).scalarSlots (j w.val.2.val) e.1 e.2) /
        (2 * Fintype.card ↥(A.endFrame d j w.val.1).space) :=
  (A.endFrame d j w.val.1).scalar_tree (A.finish_lists d hp hmargin _ _) (inhabited_frame w)
    _ _ (P.raw_uniform f w) _ hlocal

omit [Fintype S] [DecidableEq S] in
theorem scalar_variance_local (hp : A.FixedPins)
    (hmargin : ∀ v, (A.original v).card + 2 ≤ Fintype.card C)
    (χ : ↥(A.endFrame d j w.val.1).space → ℝ)
    (hlocal : ∀ x y, (A.endFrame d j w.val.1).scalarSlots (j w.val.2.val) x y = 0 →
      χ x = χ y) :
    (P.raw f w).centeredVar χ ≤
      (∑ e ∈ (A.endFrame d j w.val.1).scalarEdges,
        ((P.raw f w).clipped χ e.1 - (P.raw f w).clipped χ e.2)^2 /
          (A.endFrame d j w.val.1).scalarSlots (j w.val.2.val) e.1 e.2) /
        (2 * Fintype.card ↥(A.endFrame d j w.val.1).space) := by
  apply P.scalar_variance f w hp hmargin χ
  intro x y h
  rw [Parent.clipped,Parent.clipped,hlocal x y h,P.meanRestricted_local f w x y h]

end Draws
end Endpoint.History.Frame
end
