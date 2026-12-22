import Endpoint.HistoryCovOrder
import Endpoint.OrderCurvature
import Endpoint.OrderForestTrees
import Endpoint.RouteLikelihood

/-! # Recording the erased centers and their report slots -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History
open ReportLaw

structure ReportLog (V C : Type*) where
  erased : Finset V
  past : V → Finset V
  virtual : V → V → Option C
  report : V → Index V C

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ}

def ReportLog.add (r : ReportLog V C) (i : V) (x : V → Option C)
    (y : Index V C) : ReportLog V C where
  erased := insert i r.erased
  past := Function.update r.past i r.erased
  virtual := Function.update r.virtual i x
  report := Function.update r.report i y

namespace Frame

variable (A : Frame V C) (d : C) (j : S ↪ V) (h : Record S V C t)

def reportLog (A : Frame V C) (d : C) (j : S ↪ V) :
    {t : ℕ} → Record S V C t → ReportLog V C
  | 0, _ => ⟨∅,fun _ => ∅, fun _ _ => none, fun _ => .inl ()⟩
  | _+1, k =>
    let p := beforeLast k
    let r := A.reportLog d j p
    let v := j (lastSite k).val
    (k.2 (Fin.last _)).elim r (fun y => r.add v ((A.endFrame d j p).memo v) y)

lemma log_snoc (i : Free h) (e : Event V C) :
    A.reportLog d j (snoc h i e) =
      e.elim (A.reportLog d j h) (fun y => (A.reportLog d j h).add (j i.val)
        ((A.endFrame d j h).memo (j i.val)) y) := by
  have hsite : (lastSite (snoc h i e)).val = i.val :=
    Fin.snoc_last (α := fun _ : Fin (t+1) => S) i.val h.1
  have he : (snoc h i e).2 (Fin.last t) = e := by simp [snoc]
  simp only [reportLog, hsite, he, prefix_snoc]

theorem erased_iff (k : V) :
    k ∈ (A.reportLog d j h).erased ↔ ∃ r, h.2 r ≠ none ∧ schedule j h r = k := by
  induction t with
  | zero => simp [reportLog]
  | succ n ih =>
    obtain ⟨⟨u,i,e⟩,rfl⟩ := snocEquiv.surjective h
    rw [show snocEquiv ⟨u,i,e⟩ = snoc u i e from rfl, log_snoc, schedule_snoc, Fin.exists_fin_succ']
    cases e <;> simp [snoc,ReportLog.add,ih,eq_comm, and_comm, or_comm]

theorem past_subset (k : V) :
    (A.reportLog d j h).past k ⊆ (A.reportLog d j h).erased := by
  induction t with
  | zero => simp [reportLog]
  | succ n ih =>
    obtain ⟨⟨u,i,e⟩,rfl⟩ := snocEquiv.surjective h
    rw [show snocEquiv ⟨u,i,e⟩ = snoc u i e from rfl, log_snoc]
    cases e with
    | none => exact ih u
    | some y =>
      by_cases he : k = j i.val
      · simp [ReportLog.add,he]
      · simpa only [Option.elim,ReportLog.add,Function.update_of_ne he] using
          (ih u).trans (subset_insert (j i.val) _)

theorem erased_subset [DecidableEq S] :
    (A.reportLog d j h).erased ⊆ (selected h.1).image j := by
  intro k hk
  obtain ⟨r,_,rfl⟩ := (A.erased_iff d j h k).mp hk
  exact mem_image.mpr ⟨_,mem_image.mpr ⟨r,mem_univ _,rfl⟩,rfl⟩

theorem past_small [DecidableEq S] {b : ℝ} (hs : Small A.graph j b (selected h.1)) (i : V) :
    ((A.graph.neighborFinset i ∩ (A.reportLog d j h).past i).card : ℝ) ≤ b := by
  refine le_trans ?_ (hs i)
  apply Nat.cast_le.mpr
  exact card_le_card (inter_subset_inter Subset.rfl
    ((A.past_subset d j h i).trans (A.erased_subset d j h)))

end Frame
end Endpoint.History
end
