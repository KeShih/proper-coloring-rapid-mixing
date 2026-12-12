import Endpoint.ErrScoreCutoffCost
import Endpoint.ErrScoreLiftSupport

/-! # Lifting a child to a passing parent -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame.Draws

open ReportLaw JointReport Masks

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}
    {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
    (P : A.Draws d j good W) (f : (V → C) → ℝ)

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)
local notation "ν" => (A.parentWeight d j good)

variable {L : ∀ w : A.Chosen d j good, (P.raw f w).Lift ↥A.space}
    (b : ∀ w : A.Chosen d j good, Parent.Cutoff (L w))

omit [Fintype S] [DecidableEq S] in
theorem fits_exists (w : I) (y : Index V C)
    (he : (B w.val.1).eventMass (j w.val.2.val) (some y) ≠ 0)
    (x : V → C) (hx : x ∈ ((B w.val.1).next (j w.val.2.val) d (some y)).space) :
    ∃ σ, P.fits f w y x σ := by
  let D := B w.val.1
  let i := j w.val.2.val
  let X := (D.next i d (some y)).space
  let g : (V → C) → ℝ := fun z => if z = x then 1 else 0
  have hg : finE X g ≠ 0 := by
    have hc := (Nat.cast_pos (α := ℝ)).mpr (card_pos.mpr (show X.Nonempty from ⟨x,hx⟩))
    have h : finE X g = 1 / (X.card : ℝ) := by
      simp [finE,g,show x ∈ X from hx]
    exact h.trans_ne (one_div_ne_zero hc.ne')
  have hn := D.eventMass_push d i (some y) g
  by_contra h
  apply mul_ne_zero he hg
  rw [← hn,finE,sum_eq_zero,zero_div]
  intro σ hσ
  by_cases hσ' : D.prob i (some y) σ = 0
  · exact mul_eq_zero_of_left hσ' _
  have hs : (P.raw f w).p ⟨σ,hσ⟩ y ≠ 0 := by
    change D.likelihood i y σ ≠ 0
    simpa only [prob,if_pos (show D.live i from w.property.2.2)] using hσ'
  have he' : outcome i d (some y) σ ≠ x := by
    intro he'
    apply h
    refine ⟨⟨σ,hσ⟩,hs,?_⟩
    intro k hk _
    rw [← he']
    simp [outcome,Erasure.project,recolor,show k ≠ i from hk.ne.symm]
  simp [g,he']

omit [Fintype S] [DecidableEq S] in
theorem cutoffWeight_eq (hl : P.CutoffLocal f b) (w : I) (y : Index V C)
    (x : V → C) (σ : ↥(B w.val.1).space) (hs : P.fits f w y x σ) :
    P.cutoffWeight f b w y x = (P.raw f w).t σ y * (b w).π σ y := by
  have hh : ∃ σ, P.fits f w y x σ := ⟨σ,hs⟩
  rw [cutoffWeight,dif_pos hh]
  exact congrArg₂ (· * ·) (P.ratio_on_pass f w y hh.choose σ hh.choose_spec.1 hs.1)
    (hl w y hh.choose σ hh.choose_spec.1 hs.1 fun k ha hk =>
      (hh.choose_spec.2 k ha hk).trans (hs.2 k ha hk).symm)

omit [Fintype S] [DecidableEq S] in
theorem cutoff_pass (w : I) (y : Index V C) (σ : ↥(B w.val.1).space)
    (hs : (P.raw f w).p σ y ≠ 0) (k : V) :
    (tests y k).check (A.readSlots d j w σ.val k) = true := by
  by_contra hn
  apply hs
  let D := B w.val.1
  let i := j w.val.2.val
  change D.likelihood i y σ.val = 0
  rw [likelihood,chance_eq,ReportLaw.mass,if_neg,zero_div]
  exact fun hall => hn (hall k)

omit [Fintype S] [DecidableEq S] in
theorem cutoff_slot_agree (w : I) (y : Index V C) (σ τ : ↥(B w.val.1).space)
    (he : ∀ k, (B w.val.1).graph.Adj (j w.val.2.val) k → tests y k = .any →
      σ.val k = τ.val k) (k : V) (hk : tests y k = .any) :
    A.readSlots d j w σ.val k = A.readSlots d j w τ.val k := by
  by_cases ha : (B w.val.1).graph.Adj (j w.val.2.val) k
  · simp [readSlots,slots,ha,he k ha hk]
  simp [readSlots,slots,ha]

end Endpoint.History.Frame.Draws
end
