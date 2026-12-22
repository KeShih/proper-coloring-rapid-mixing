import Endpoint.ErrScoreClipFlip
import Endpoint.ErrScoreCutoffThreshold
import Endpoint.ErrScoreScalar

/-! # Clipping the common mean for the scalar variance comparison -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open Cutoff
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (A : Frame V C) (i : V) {a b : ℝ}

local notation "Q" => (Fintype.card C : ℝ)

/-- The transition intervals for the two statistics are [2a q,3a q] and
[b q,2b q]. A zero mask density here denotes a cutoff on all slots. -/
def clip (a b : ℝ) (x : ↥A.space) : ℝ :=
  1 - root (a / 2) (4*b) 0 Q (A.legalCount i x) (A.holderPeak i x)

lemma clip_bounds (x : ↥A.space) : 0 ≤ A.clip i a b x ∧ A.clip i a b x ≤ 1 :=
  ⟨sub_nonneg.mpr (root_bounds ..).2, sub_le_self _ (root_bounds ..).1⟩

variable (ha : 0 < a) (hb : 0 < b) (hq : 0 < (Fintype.card C : ℝ))
include ha hb hq

theorem clip_slope (x y : ↥A.space) : A.clip i a b x - A.clip i a b y ≤
    scale (a/2) (4*b) 0 * A.scalarSlots i x y / Q := by
  obtain ⟨hc,hm⟩ := A.stats_slots i x y
  obtain ⟨hc',hm'⟩ := A.stats_slots i y x
  rw [A.scalarSlots_symm i y x] at hc' hm'
  unfold clip
  rw [sub_sub_sub_cancel_left]
  refine (le_abs_self _).trans (root_diff (by linarith : 0 < a / 2)
    (by linarith : 8 * 0 < 4*b) hq (A.scalarSlots_nonneg i x y) ?_ ?_)
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clip_pos {x : ↥A.space} (hx : 0 < A.clip i a b x) :
    2 * a * Q < A.legalCount i x ∧ A.holderPeak i x < 2*b*Q := by
  by_contra! hn
  have he : A.legalCount i x ≤ 4 * (a/2) * Q + 2*0*Q ∨
      4*b*Q/2 - 2*0*Q ≤ A.holderPeak i x := by
    rcases le_or_gt (A.legalCount i x) (2*a*Q) with h|h
    · left; linarith
    · right; linarith [hn h]
  rw [clip,root_one (by linarith : 0 < a / 2) (by linarith : 8 * 0 < 4*b) hq he] at hx
  linarith

theorem clip_low {x : ↥A.space} (hx : A.clip i a b x ≠ 1) :
    A.legalCount i x < 3*a*Q ∨ b*Q < A.holderPeak i x := by
  by_contra! h
  apply hx
  rw [clip,sub_eq_self]
  exact root_zero (by linarith : 0 < a / 2) (by linarith : 8 * 0 < 4*b) hq
    (by linarith [h.1]) (by linarith [h.2])

theorem clip_boundary (haq : 2 ≤ a*Q) {x y : ↥A.space}
    (h : (x,y) ∈ A.scalarEdges) (hy : A.clip i a b y < A.clip i a b x) :
    A.legalCount i x ≤ 4*a*Q ∨ b*Q/2 ≤ A.holderPeak i x := by
  obtain ⟨hl,hm⟩ := A.stats_flip i h
  rcases A.clip_low i ha hb hq (ne_of_lt (hy.trans_le (A.clip_bounds i x).2)) with hl' | hm'
  · left; linarith
  · right; linarith

end Endpoint.History.Frame
end
