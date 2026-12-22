import Endpoint.ErrScoreScalarActual
import Endpoint.ErrScoreClipBoundary
import Endpoint.ErrScoreCenter
import Endpoint.DrawEstimateSlots

/-! # A clipped common center for the eight-mask experiment -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section
namespace Endpoint.History.Frame
open ReportLaw Masks Reports

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (good : Record S V C t → Prop) {ρ : ℝ} (hρ : 0 < ρ) (hs : 9 * ρ ≤ 1/8)
  (c₁ : ℝ) (reg : A.Chosen d j good → (V → Option C) → Bool)
  (f : (V → C) → ℝ) {a b D : ℝ} {bad : (V → C) → Prop} [DecidablePred bad]

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)
local notation "Q" => (Fintype.card C : ℝ)
local notation "P" => (A.centeredDraws d j good hρ hs c₁ reg f (clipAt a b))

theorem clipped_scalar (hirr : (P).IrregularBad f bad) (h : A.ExceptionThreshold j good bad a b D)
    (ha : ρ < a) (hb : 8 * ρ < b) (hr : (P).RegularAt f a b)
    (hreg : ∀ w : I, ∀ x : ↥(B w.val.1).space, ((P).raw f w).regular x →
      a * Q ≤ (Reports.legal (readDomain w) (A.readSlots d j w x.val)).card ∧
      ∀ z, ((holders (readDomain w) (A.readSlots d j w x.val) z).card : ℝ) ≤ 2*b*Q)
    (hp : A.FixedPins) (hmargin : ∀ v, (A.original v).card + 2 ≤ Fintype.card C)
    (haq : 2 ≤ a * Q) (hlarge : 8 ≤ ρ * Q)
    (hvirt : 4 * (D + 4*b*Q) ≤ a*Q) (hvirt' : 4*D + 16*ρ*Q ≤ a*Q)
    (w : I) :
    ((P).raw f w).scalarCost ≤ scalarCoefficient ρ a (Cutoff.scale (a/2) (4*b) 0) *
      ((P).pairJ f w + ((P).thresholdCutoff f hirr h ha hb w).U) := by
  let F := B w.val.1
  let i := j w.val.2.val
  have hQ : 0 < Q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (F.slack i))
  have ha' := hρ.trans ha
  have hb' : 0 < b := (mul_pos (by norm_num) hρ).trans hb
  have hv : ((F.original i \ F.graph.neighborFinset i).card : ℝ) ≤ D :=
    (Nat.cast_le.mpr (card_le_card
      (A.virtual_in_selected d j w.val.1 w.val.2 h.initial w.property.2.1))).trans
      (h.cap _ w.property.1 i)
  have hloc (x y : ↥F.space) (he : F.scalarSlots i x y = 0) :
      F.clip i a b x = F.clip i a b y := by
    have h1 := F.clip_slope i ha' hb' hQ x y
    have h2 := F.clip_slope i ha' hb' hQ y x
    rw [F.scalarSlots_symm i y x] at h2
    rw [he,mul_zero,zero_div] at h1 h2
    exact le_antisymm (sub_nonpos.mp h1) (sub_nonpos.mp h2)
  have hv1 := (mul_le_mul_of_nonneg_left (add_le_add_left hv (4*b*Q)) (by norm_num : (0:ℝ) ≤ 4)).trans hvirt
  have hv2 := (add_le_add_left (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4))
    (16*ρ*Q)).trans hvirt'
  exact A.eight_scalar d j good hρ hs c₁ (A.eightCenter d j good hρ hs c₁ reg f (clipAt a b))
    reg f w hp hmargin ha' hlarge hv1 hv2 (hreg w)
    ((P).clip_covers f hirr h ha hb hr w) hloc (fun x y _ => F.clip_slope i ha' hb' hQ x y)
    ((P).clip_edge f hirr h ha hb haq w)
    (A.centeredDraws_scalar d j good hρ hs c₁ reg f (clipAt a b) w)

end Endpoint.History.Frame
