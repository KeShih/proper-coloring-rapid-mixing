import Endpoint.ErrScoreCutoffVariation
import Endpoint.ErrScoreCutoffMake
import Endpoint.ErrScoreCutoffSlots

/-! # The squared threshold cutoff on the actual ordered history -/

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


variable {a b D : ℝ} {bad : (V → C) → Prop} [DecidablePred bad]
  (hirr : P.IrregularBad f bad) (h : A.ExceptionThreshold j good bad a b D)
  (ha : P.ρ < a) (hb : 8 * P.ρ < b)

omit [DecidableEq C] in
private lemma color_card_pos (d : C) : 0 < Fintype.card C :=
  Fintype.card_pos_iff.mpr ⟨d⟩

/-- Every positive cutoff on a supported report lifts only to the bad event. -/
def thresholdCutoff (w : I) : Parent.Cutoff (P.historyLift f bad hirr w) :=
  P.historyCutoff f hirr h w
    (fun x y => Cutoff.value (readDomain w) a b P.ρ (A.readSlots d j w x.val) y)
    (fun _ _ => (Cutoff.value_bounds ..).1)
    (fun _ _ => (Cutoff.value_bounds ..).2)
    (fun x y _ hp => Cutoff.value_support (readDomain w) a b P.ρ
      (A.readSlots d j w x.val) y ha hb (color_card_pos d) hp)

theorem threshold_one (w : I) (x : ↥(B w.val.1).space) (y : Index V C)
    (ht : 0 < (P.raw f w).t x y)
    (hn : ((Reports.legal (readDomain w) (A.readSlots d j w x.val)).card : ℝ) ≤
        4 * a * Fintype.card C ∨
      ∃ c, b * Fintype.card C / 2 ≤
        ((Reports.holders (readDomain w) (A.readSlots d j w x.val) c).card : ℝ)) :
    (P.thresholdCutoff f hirr h ha hb w).π x y = 1 :=
  Cutoff.value_one (readDomain w) a b P.ρ (A.readSlots d j w x.val) y ha hb
    (color_card_pos d) (r := (B w.val.1).graph.neighborFinset (j w.val.2.val)) ht hn

theorem threshold_local : P.CutoffLocal f (P.thresholdCutoff f hirr h ha hb) := by
  intro w y σ τ hs ht he
  exact Cutoff.value_local (readDomain w) a b P.ρ (A.readSlots d j w σ.val) y
    (A.readSlots d j w τ.val)
    (fun k _ _ => ⟨P.cutoff_pass f w y σ hs k, P.cutoff_pass f w y τ ht k⟩)
    (fun k _ hk => cutoff_slot_agree w y σ τ he k hk)

/-- The count in the variation estimate is exactly the charge used by the
ordered child, including virtual slots and histories of zero weight. -/
theorem threshold_variation :
    P.CutoffVariation f (P.thresholdCutoff f hirr h ha hb) (Cutoff.diffC a b P.ρ) := by
  intro w y he x hx z hz
  have hz' := A.next_mem_of_orderTree d j w.val.1 w.val.2 (some y) hz
  obtain ⟨σ, hs⟩ := P.fits_exists f w y he x hx
  obtain ⟨τ, ht⟩ := P.fits_exists f w y he z hz'
  apply P.cutoff_variation_aux f _ (P.threshold_local f hirr h ha hb) w y hs ht
  exact Cutoff.value_diff (readDomain w) a b P.ρ (A.readSlots d j w σ.val) y ha hb
    (color_card_pos d) (A.readSlots d j w τ.val) _
    ((A.orderForest d j t).k_nonneg _ _ _ _) (P.cutoff_slot_bound f w y x z σ τ hs ht)
    (fun k _ _ => ⟨P.cutoff_pass f w y σ hs.1 k, P.cutoff_pass f w y τ ht.1 k⟩)

theorem threshold_L (ht : t < Fintype.card S) :
    (A.orderForest d j t).L (A.markedPairing d j ht)
      (A.markedScore d j (A.selectedScore d j good
        (P.cutoffScore f (P.thresholdCutoff f hirr h ha hb)))) ≤
      2 * Cutoff.diffC a b P.ρ * avg ν (fun w => (P.thresholdCutoff f hirr h ha hb w).U) :=
  P.cutoff_L f _ ht (P.threshold_local f hirr h ha hb) (Cutoff.diffC_nonneg _ _ _)
    (P.threshold_variation f hirr h ha hb)

end Endpoint.History.Frame.Draws
end
