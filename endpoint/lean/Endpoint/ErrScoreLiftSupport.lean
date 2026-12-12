import Endpoint.ErrScoreLiftSlots

/-! # Irregular assignments and positive cutoffs imply an original exception -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open Masks ReportLaw

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}
  {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  {a b D : ℝ} {bad : (V → C) → Prop}

local notation "I" => (A.Chosen d j good)
local notation "Q" => (Fintype.card C : ℝ)
abbrev readDomain (w : I) := (A.endFrame d j w.val.1).original (j w.val.2.val)

structure ExceptionThreshold (A : Frame V C) (j : S ↪ V) (good : Record S V C t → Prop)
    (bad : (V → C) → Prop) (a b D : ℝ) : Prop where
  initial : ∀ i, A.original i = A.graph.neighborFinset i
  cap : ∀ h, good h → Small A.graph j D (selected h.1)
  legal : D ≤ a * Q
  holders : D ≤ b * Q / 10
  event : ∀ σ ∈ A.space, ∀ i ∈ Set.range j,
    (availCard A.graph A.palette σ i : ℝ) < 10 * a * Q ∨
      (∃ c, b * Q / 10 < A.multiplicity i σ c) → bad σ

def Danger (a b : ℝ) (s : Finset V) (x : V → Option C) : Prop :=
  ((Reports.legal s x).card : ℝ) < 6 * a * Q ∨
  ∃ c, b * Q / 4 < (Reports.holders s x c).card

theorem ExceptionThreshold.support (h : A.ExceptionThreshold j good bad a b D)
    (w : I) (x : V → C) (he : Danger a b (readDomain w) (A.readSlots d j w x))
    (σ : V → C) (hσ : σ ∈ A.space)
    (hp : A.path d (schedule j w.val.1) w.val.1.2 σ ≠ 0)
    (hx : project d (schedule j w.val.1) w.val.1.2 σ = x) : bad σ := by
  subst x
  let i := j w.val.2.val
  let y := A.readSlots d j w (project d (schedule j w.val.1) w.val.1.2 σ)
  let n := (A.graph.neighborFinset i ∩ (selected w.val.1.1).image j).card
  have hn : (n : ℝ) ≤ D := h.cap w.val.1 w.property.1 i
  have hp' : 0 ≤ D := (Nat.cast_nonneg _).trans hn
  refine h.event σ hσ i ⟨w.val.2.val,rfl⟩ ?_
  rcases he with he | ⟨c,hc⟩
  · left
    have hi : (availCard A.graph A.palette σ i : ℝ) ≤
        (Reports.legal (readDomain w) y).card + (n : ℝ) := by
      exact_mod_cast A.avail_slots_history d j w hσ hp
    change ((Reports.legal (readDomain w) y).card : ℝ) < 6 * a * Q at he
    linarith only [hi,he,hn,hp',h.legal]
  · right
    refine ⟨c,?_⟩
    have hi : ((Reports.holders (readDomain w) y c).card : ℝ) ≤
        A.multiplicity i σ c + (n : ℝ) := by
      exact_mod_cast A.multiplicity_history d j h.initial w σ c
    change b * Q / 4 < (Reports.holders (readDomain w) y c).card at hc
    linarith only [hi,hc,hn,hp',h.holders]

namespace Draws

variable (P : A.Draws d j good W) (f : (V → C) → ℝ)

/-- The lower bound on available colors and upper bounds on all color
multiplicities are sufficient for an assignment to be regular. -/
def RegularAt (a b : ℝ) : Prop :=
  ∀ (w : I) (x : ↥(A.endFrame d j w.val.1).space),
    a * Q ≤ (Reports.legal (readDomain w) (A.readSlots d j w x.val)).card →
    (∀ c, ((Reports.holders (readDomain w) (A.readSlots d j w x.val) c).card : ℝ) ≤ 2 * b * Q) →
    (P.raw f w).regular x

theorem irregular_of_counts (h : A.ExceptionThreshold j good bad a b D)
    (hr : P.RegularAt f a b) : P.IrregularBad f bad := by
  intro w x hx
  apply h.support w x.val
  have hn := h.cap w.val.1 w.property.1 (j w.val.2.val)
  have hp : 0 ≤ D := (Nat.cast_nonneg _).trans hn
  by_contra he
  unfold Danger at he
  push Not at he
  exact hx (hr w x (by linarith only [he.1,h.legal,hp])
    (fun c => by linarith only [he.2 c,h.holders,hp]))

variable [DecidablePred bad] (hirr : P.IrregularBad f bad)

def historyCutoff (h : A.ExceptionThreshold j good bad a b D) (w : I)
    (π : ↥(A.endFrame d j w.val.1).space → Index V C → ℝ)
    (hl : ∀ x y, 0 ≤ π x y) (hu : ∀ x y, π x y ≤ 1)
    (hs : ∀ x y, 0 < (P.raw f w).t x y → 0 < π x y →
      Danger a b (readDomain w) (A.readSlots d j w x.val)) :
    Parent.Cutoff (P.historyLift f bad hirr w) where
  π := π
  lower := hl
  upper := hu
  support x y ht hπ σ hσ := by
    obtain ⟨hp,hx⟩ := A.backKernel_support d (schedule j w.val.1) w.val.1.2 x σ hσ
    exact decide_eq_true (h.support w x.val (hs x y ht hπ) σ.val σ.property hp hx)

end Draws
end Endpoint.History.Frame
end
