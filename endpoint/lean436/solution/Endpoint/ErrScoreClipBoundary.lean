import Endpoint.ErrScoreClip

/-! # Matching the common cutoff to the exceptional score -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open Cutoff ReportLaw
variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}
  {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ)
  {a b D : ℝ} {bad : (V → C) → Prop} [DecidablePred bad]
  (hirr : P.IrregularBad f bad) (h : A.ExceptionThreshold j good bad a b D)
  (ha : P.ρ < a) (hb : 8 * P.ρ < b)

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)
local notation "Q" => (Fintype.card C : ℝ)

def clipAt (a b : ℝ) (w : I) := (B w.val.1).clip (j w.val.2.val) a b

namespace Draws

private theorem clip_threshold (w : I) (x : ↥(B w.val.1).space) (y : Index V C)
    (ht : 0 < (P.raw f w).t x y)
    (hl : (B w.val.1).legalCount (j w.val.2.val) x ≤ 4*a*Q ∨
      b*Q/2 ≤ (B w.val.1).holderPeak (j w.val.2.val) x) :
    (P.thresholdCutoff f hirr h ha hb w).π x y = 1 := by
  apply P.threshold_one f hirr h ha hb w x y ht
  rcases hl with hl|hm
  · exact .inl hl
  · let _ : Nonempty C := ⟨d⟩
    obtain ⟨c,_,hc⟩ := Finset.exists_mem_eq_sup (univ : Finset C) univ_nonempty
      (fun c => (Reports.holders (readDomain w) (A.readSlots d j w x.val) c).card)
    refine Or.inr ⟨c, ?_⟩
    rw [← hc]
    exact hm

theorem clip_edge (haq : 2 ≤ a * Q) (w : I) (x y : ↥(B w.val.1).space)
    (he : (x,y) ∈ (B w.val.1).scalarEdges) (hy : clipAt a b w y < clipAt a b w x)
    (z : Index V C) (_hp : 0 < (P.raw f w).p x z) (ht : 0 < (P.raw f w).t x z) :
    (P.thresholdCutoff f hirr h ha hb w).π x z = 1 := by
  let _ : Nonempty C := ⟨d⟩
  have hb' : 0 < b := lt_trans (mul_pos (by norm_num) P.hρ) hb
  exact P.clip_threshold f hirr h ha hb w x z ht ((B w.val.1).clip_boundary
    (j w.val.2.val) (P.hρ.trans ha) hb' (by positivity) haq he hy)

theorem clip_covers (hr : P.RegularAt f a b) (w : I) :
    (P.thresholdCutoff f hirr h ha hb w).Covers (clipAt a b w) := by
  let _ : Nonempty C := ⟨d⟩
  have hb' : 0 < b := lt_trans (mul_pos (by norm_num) P.hρ) hb
  have ha' := P.hρ.trans ha
  have hq : 0 < Q := by positivity
  let i := j w.val.2.val
  refine ⟨fun x => ((B w.val.1).clip_bounds i x).1,
    fun x => ((B w.val.1).clip_bounds i x).2, ?_, ?_⟩
  · intro x hx
    apply le_antisymm _ ((B w.val.1).clip_bounds i x).1
    by_contra! hne
    obtain ⟨hl,hm⟩ := (B w.val.1).clip_pos i ha' hb' hq hne
    apply hx
    apply hr
    · exact le_trans (by linarith [mul_pos ha' hq]) hl.le
    · intro c
      exact le_trans (Nat.cast_le.mpr (holder_peak (readDomain w)
        (A.readSlots d j w x.val) c)) hm.le
  · intro x z hx _ ht
    apply P.clip_threshold f hirr h ha hb w x z ht
    rcases (B w.val.1).clip_low i ha' hb' hq hx with hl|hm
    · left; exact hl.le.trans (by linarith [mul_pos ha' hq])
    · right; exact le_trans (by linarith [mul_pos hb' hq]) hm.le

end Draws
end Endpoint.History.Frame
end
