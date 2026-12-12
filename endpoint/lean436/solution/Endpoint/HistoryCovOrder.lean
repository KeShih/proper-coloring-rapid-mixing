import Endpoint.HistoryCovMean
import Endpoint.HistoryLossAppend

/-! # The last-position bracket, split by parents and reports -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] {t : ℕ}

abbrev Scores (S V C : Type*) (t : ℕ) :=
  ∀ h : Record S V C t, Free h → Event V C → (V → C) → ℝ

def lastScore (H : Scores S V C t) (k : Record S V C (t+1)) : (V → C) → ℝ :=
  let z := snocEquiv.symm k
  H z.1 z.2.1 z.2.2

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] in
@[simp] lemma lastScore_snoc (H : Scores S V C t) (h : Record S V C t)
    (i : Free h) (e : Event V C) : lastScore H (snoc h i e) = H h i e := by
  change lastScore H (snocEquiv ⟨h,i,e⟩) = _
  exact congrArg (fun z : Σ h : Record S V C t, Free h × Event V C => H z.1 z.2.1 z.2.2)
    (snocEquiv.symm_apply_apply ⟨h,i,e⟩)

namespace Frame

variable (A : Frame V C) (d : C) (j : S ↪ V)

def markedScore (H : Scores S V C t)
    (k : {k : Record S V C (t+1) // A.marked d j k}) : (V → C) → ℝ :=
  lastScore H k.val

omit [Fintype S] [DecidableEq S] in
lemma cov_product_ne_zero (a : Fin t → V) (y : Trace V C t)
    (h : A.mass d a y ≠ 0) : A.product d a y ≠ 0 := by
  intro hz
  exact h (by simp [history_mass, hz])

omit [Fintype S] [DecidableEq S] in
lemma cov_space_nonempty (a : Fin t → V) (y : Trace V C t)
    (h : A.mass d a y ≠ 0) : (A.finish d a y).space.Nonempty := by
  by_contra hn
  exact h (by simp [history_mass,not_nonempty_iff_eq_empty.mp hn])

omit [Fintype S] in
lemma last_cov (k : Record S V C (t+1)) (hk : A.marked d j k)
    (f H : (V → C) → ℝ) :
    (A.childLaw d j k).cov ((A.markedChannel d j t).F f k) H =
    finE (A.endFrame d j k).space (fun x =>
      (A.endMean d j f k x - finE (A.endFrame d j k).space (A.endMean d j f k)) * H x) := by
  have hn : (A.childSpace d j k).Nonempty :=
    A.cov_space_nonempty d _ _ hk.1.ne'
  have hf : finE (A.childSpace d j k) ((A.markedChannel d j t).F f k) =
      finE (A.childSpace d j k) (A.endMean d j f k) :=
    finE_congr _ (fun _ hx => A.markedChannel_F d j k f hk.1.ne' hx)
  simp only [Insertion.Law.cov, Insertion.Law.centered, childLaw, padded_mean _ _ hn, hf]
  refine finE_congr _ fun x hx => ?_
  rw [A.markedChannel_F d j k f hk.1.ne' hx]
  rfl

def eventCov (d : C) (F : (V → C) → ℝ) (i : V) (e : Event V C) (H : (V → C) → ℝ) :=
  finE (A.next i d e).space (fun x =>
    (A.update i e F x - finE (A.next i d e).space (A.update i e F)) * H x)

def eventSq (d : C) (i : V) (e : Event V C) (H : (V → C) → ℝ) :=
  finE (A.next i d e).space (fun x => H x ^ 2)

theorem sum_marks (ht : t < Fintype.card S) (g : Record S V C (t+1) → ℝ) :
    (∑ k, (A.markedPairing d j ht).mass k * g k.val) =
    ∑ h : Record S V C t, A.ord d j h * ∑ i : Free h, ∑ e : Event V C,
      if A.marked d j (snoc h i e) then
        (A.endFrame d j h).eventMass (j i.val) e * g (snoc h i e) else 0 := by
  let value := fun k : Record S V C (t+1) =>
    if A.marked d j k then ((Fintype.card S : ℝ) - t) * A.ord d j k * g k else 0
  calc
    _ = ∑ k, value k := by
      unfold value
      rw [← sum_filter, sum_subtype _ (show ∀ k : Record S V C (t+1),
        k ∈ univ.filter (A.marked d j) ↔ A.marked d j k from fun _ => by simp)]
      refine sum_congr rfl fun k _ => ?_
      rw [(A.markedPairing d j ht).weight (Fin.last t) k]
      change ((Fintype.card S : ℝ) - t) * A.ord d j (Order.reorder (Fin.last t) k.val) *
        g k.val = ((Fintype.card S : ℝ) - t) * A.ord d j k.val * g k.val
      rw [Order.reorder_last]
    _ = _ := by
      rw [sum_snoc]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_sum]
      refine sum_congr (by ext i; simp) fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      unfold value
      by_cases hm : A.marked d j (snoc h i e)
      · rw [if_pos hm, if_pos hm, A.ord_snoc d j h i e ht, mul_assoc]
      · rw [if_neg hm, if_neg hm, mul_zero]

theorem bracket_snoc (ht : t < Fintype.card S) (f : (V → C) → ℝ) (H : Scores S V C t) :
    (A.markedPairing d j ht).bracket ((A.markedChannel d j t).F f)
      (A.markedScore d j H) (Fin.last t) =
    ∑ h : Record S V C t, A.ord d j h * ∑ i : Free h, ∑ e : Event V C,
      if A.marked d j (snoc h i e) then
        (A.endFrame d j h).eventMass (j i.val) e *
          (A.endFrame d j h).eventCov d (A.endMean d j f h) (j i.val) e (H h i e) else 0 := by
  let g := fun k : Record S V C (t+1) => finE (A.endFrame d j k).space (fun x =>
    (A.endMean d j f k x - finE (A.endFrame d j k).space (A.endMean d j f k)) * lastScore H k x)
  refine Eq.trans ?_ ((A.sum_marks d j ht g).trans ?_)
  · unfold Insertion.Pairing.bracket
    refine sum_congr rfl fun k _ => ?_
    change _ * (A.childLaw d j (Order.reorder (Fin.last t) k.val)).cov
      ((A.markedChannel d j t).F f (Order.reorder (Fin.last t) k.val)) (lastScore H k.val) = _
    rw [Order.reorder_last, A.last_cov d j _ k.property]
  · simp only [g, endFrame_snoc, endMean_snoc, lastScore_snoc, eventCov]

theorem Q_snoc (ht : t < Fintype.card S) (H : Scores S V C t) :
    (A.markedPairing d j ht).Q (A.markedScore d j H) =
    ∑ h : Record S V C t, A.ord d j h * ∑ i : Free h, ∑ e : Event V C,
      if A.marked d j (snoc h i e) then
        (A.endFrame d j h).eventMass (j i.val) e *
          (A.endFrame d j h).eventSq d (j i.val) e (H h i e) else 0 := by
  let g := fun k : Record S V C (t+1) =>
    finE (A.endFrame d j k).space (fun x => lastScore H k x ^ 2)
  refine Eq.trans ?_ ((A.sum_marks d j ht g).trans ?_)
  · unfold Insertion.Pairing.Q
    refine sum_congr rfl fun k _ => ?_
    change _ * (A.childLaw d j (Order.reorder (Fin.last t) k.val)).second
      (lastScore H k.val) = _
    have hn : (A.childSpace d j k.val).Nonempty :=
      A.cov_space_nonempty d _ _ k.property.1.ne'
    rw [Order.reorder_last, Insertion.Law.second, childLaw, padded_mean _ _ hn]
    rfl
  · simp only [g, endFrame_snoc, lastScore_snoc, eventSq]

end Frame
end Endpoint.History
end
