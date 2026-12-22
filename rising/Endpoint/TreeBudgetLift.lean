import Endpoint.HistoryLossStep
import Endpoint.HistoryLossAppend

/-! # Every coloring of a positive-mass child has a passing parent -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C)

theorem event_lift (i : V) (e : Event V C) (hm : A.eventMass i e ≠ 0)
    (τ : V → C) (ht : τ ∈ (A.next i d e).space) :
    ∃ σ : ↥A.space, A.prob i e σ.val ≠ 0 ∧ outcome i d e σ.val = τ := by
  let b := fun x : V → C => if x = τ then (1 : ℝ) else 0
  have hp := A.eventMass_push d i e b
  have hcard : 0 < ((A.next i d e).space.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (A.next i d e).space.Nonempty from ⟨τ,ht⟩)
  have hne : finE (A.next i d e).space b ≠ 0 := by
    simp only [finE, b, sum_ite_eq', if_pos ht]
    exact div_ne_zero one_ne_zero hcard.ne'
  have hl := hp.trans_ne (mul_ne_zero hm hne)
  unfold finE at hl
  have hsum : (∑ σ ∈ A.space, A.prob i e σ * b (outcome i d e σ)) ≠ 0 := by
    intro hz
    exact hl (by rw [hz, zero_div])
  obtain ⟨x,hx,hpos⟩ := exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨⟨x, hx⟩, left_ne_zero_of_mul hpos, ?_⟩
  by_contra h
  exact right_ne_zero_of_mul hpos (if_neg h)

variable (j : S ↪ V) (h : Record S V C t) (i : Free h)

theorem childSpace_snoc (e : Event V C) :
    A.childSpace d j (snoc h i e) = ((A.endFrame d j h).next (j i.val) d e).space :=
  congrArg Frame.space (A.endFrame_snoc d j h i e)

theorem lift_child (y : Index V C)
    (hm : (A.endFrame d j h).eventMass (j i.val) (some y) ≠ 0)
    (τ : ↥(A.childSpace d j (snoc h i (some y)))) :
    ∃ σ : ↥(A.endFrame d j h).space, (A.endFrame d j h).likelihood (j i.val) y σ.val ≠ 0 ∧
      outcome (j i.val) d (some y) σ.val = τ.val := by
  have ht : τ.val ∈ ((A.endFrame d j h).next (j i.val) d (some y)).space := by
    rw [← A.childSpace_snoc d j h i]
    exact τ.property
  obtain ⟨σ,hσ,he⟩ := (A.endFrame d j h).event_lift d _ _ hm τ.val ht
  refine ⟨σ,?_,he⟩
  rw [prob] at hσ
  split at hσ
  · exact hσ
  exact (hσ rfl).elim

end Endpoint.History.Frame
