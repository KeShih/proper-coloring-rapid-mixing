import Endpoint.ErrScoreLift
import Endpoint.SpareTailAvail
import Endpoint.OrderForestTrees

/-! # Original slot counts on selected histories -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open Masks ReportLaw

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}

variable (A : Frame V C) (d : C) (j : S ↪ V)

lemma original_finish (a : Fin t → V) (y : Trace V C t) :
    (A.finish d a y).original = A.original := by
  induction t generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [finish, ih]
    cases y 0 with
    | none => rfl
    | some z =>
      simp only [next]
      split <;> rfl

def multiplicity (i : V) (σ : V → C) (c : C) : ℕ :=
  ((A.graph.neighborFinset i).filter fun k => σ k = c).card

variable {good : Record S V C t → Prop}

local notation "I" => (A.Chosen d j good)

def readSlots (w : I) (x : V → C) :=
  let b := A.endFrame d j w.val.1
  let i := j w.val.2.val
  slots (b.memo i) b.graph i x

omit [DecidableEq S] [Fintype S] in
theorem readSlots_eq (w : I) (σ : V → C) (k : V)
    (hk : A.graph.Adj (j w.val.2.val) k)
    (hfree : ∀ l, schedule j w.val.1 l ≠ k) :
    A.readSlots d j w (project d (schedule j w.val.1) w.val.1.2 σ) k = some (σ k) := by
  have hp := (A.product_positive d _ _ w.property.2.1).ne'
  have hv : (A.endFrame d j w.val.1).graph.Adj (j w.val.2.val) k := by
    apply (A.finish_adj d hp _ _).mpr
    refine ⟨hk, fun l _ => ⟨?_, (hfree l).symm⟩⟩
    exact fun e => w.val.2.property ⟨l, (j.injective e).symm⟩
  simp only [readSlots,slots,if_pos hv,exterior d _ _ σ k hfree]

omit [Fintype S] in
theorem multiplicity_history (hinit : ∀ i, A.original i = A.graph.neighborFinset i)
    (w : I) (σ : V → C) (c : C) :
    let i := j w.val.2.val
    let b := A.endFrame d j w.val.1
    (Reports.holders (b.original i)
        (A.readSlots d j w (project d (schedule j w.val.1) w.val.1.2 σ)) c).card ≤
      A.multiplicity i σ c +
      (A.graph.neighborFinset i ∩ (selected w.val.1.1).image j).card := by
  dsimp only
  rw [endFrame,original_finish,hinit]
  unfold multiplicity
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro k hk
  obtain ⟨hk,hs⟩ := mem_filter.mp hk
  by_cases h : k ∈ (selected w.val.1.1).image j
  · exact mem_union_right _ (mem_inter.mpr ⟨hk,h⟩)
  have hf : ∀ l, schedule j w.val.1 l ≠ k := fun l e =>
    h (mem_image.mpr ⟨w.val.1.1 l, mem_image.mpr ⟨l,mem_univ _,rfl⟩,e⟩)
  rw [SimpleGraph.mem_neighborFinset] at hk
  rw [A.readSlots_eq d j w σ k hk hf] at hs
  rw [← SimpleGraph.mem_neighborFinset] at hk
  exact mem_union_left _ (mem_filter.mpr ⟨hk,Option.some.inj hs⟩)

lemma avail_slots_history (w : I) {σ : V → C} (hσ : σ ∈ A.space)
    (hp : A.path d (schedule j w.val.1) w.val.1.2 σ ≠ 0) :
    let i := j w.val.2.val
    let b := A.endFrame d j w.val.1
    availCard A.graph A.palette σ i ≤
      (Reports.legal (b.original i) (A.readSlots d j w
        (project d (schedule j w.val.1) w.val.1.2 σ))).card +
      (A.graph.neighborFinset i ∩ (selected w.val.1.1).image j).card := by
  let h := w.val.1
  let b := A.endFrame d j h
  let i := j w.val.2.val
  have : Nonempty (Fin t ↪ S) := ⟨h.1⟩
  have hm : A.joint d j h σ ≠ 0 :=
    mul_ne_zero (show tupleWeight S t ≠ 0 by unfold tupleWeight; positivity) hp
  have ht := A.avail_history d j σ h hσ hm i w.property.2.2
  rw [availCard,availCard,avail_eq (b.original i) (b.memo i) b.graph b.palette i
    (b.sub i) (b.legal i w.property.2.2)] at ht
  exact ht

end Endpoint.History.Frame
end
