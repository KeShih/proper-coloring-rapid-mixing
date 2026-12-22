import Endpoint.HistoryInsertSuffix
import Endpoint.OrderCountHistory

/-! # Inserting the last report at an arbitrary position -/

open Finset Endpoint.Order

noncomputable section

namespace Endpoint.History.Frame
open ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ} {A : Frame V C} {d : C}

private lemma move_front {X : Type*} (a : Fin (t+1) → X) :
    a ∘ move 0 = Fin.cons (a (Fin.last t)) (a ∘ Fin.castSucc) := by
  funext v
  refine Fin.cases ?_ (fun j => ?_) v
  · simp [move_self]
  · simpa only [Function.comp_apply, Fin.cons_succ, Fin.zero_succAbove] using
      congrArg a (move_other (0 : Fin (t+1)) j)

private lemma move_tail {X : Type*} (a : Fin (t+2) → X) (r : Fin (t+1)) :
    a ∘ move r.succ = Fin.cons (a 0) (Fin.tail a ∘ move r) := by
  funext v
  refine Fin.cases ?_ (fun j => ?_) v
  · have h := move_other r.succ 0
    rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero r)] at h
    simp [h]
  · simp only [Function.comp_apply, Fin.cons_succ, Fin.tail_def]
    refine Fin.succAboveCases r ?_ (fun k => ?_) j
    · simp
    · rw [← Fin.succ_succAbove_succ,move_other,move_other,Fin.succ_castSucc]

private lemma drop_last {X : Type*} (a : Fin (t+2) → X) :
    a ∘ (Fin.castSucc : Fin (t+1) → _) =
      Fin.cons (a 0) (Fin.tail a ∘ Fin.castSucc) := by
  funext v
  refine Fin.cases ?_ (fun j => ?_) v
  · rfl
  · simp [Fin.tail_def, Fin.castSucc_succ]

private lemma front_step {a : Fin t → V} {e : Trace V C t}
    {i j : V} {z : Index V C} {y : Event V C} (h : i ≠ j)
    (hf : A.factor j y ≠ 0)
    (hg : (A.next j d y).product d (Fin.cons i a) (Fin.cons (some z) e) ≠ 0)
    (hm : y ≠ none → unpinnedPair z j) :
    (A.finish d (Fin.cons i (Fin.cons j a)) (Fin.cons (some z) (Fin.cons y e))).space =
      ((A.next j d y).finish d (Fin.cons i a) (Fin.cons (some z) e)).space ∧
    A.product d (Fin.cons i (Fin.cons j a)) (Fin.cons (some z) (Fin.cons y e)) =
      A.factor j y * (A.next j d y).product d (Fin.cons i a) (Fin.cons (some z) e) := by
  rw [product,Fin.cons_zero,Fin.cons_zero] at hg
  obtain ⟨he,ha⟩ := exchange (d := d) y h hf (left_ne_zero_of_mul hg) hm
  obtain ⟨hs,hp⟩ := ha.suffix d a e
  simp only [finish,product,Fin.cons_zero,Fin.tail_cons]
  exact ⟨hs,by rw [← mul_assoc,he,hp,mul_assoc]⟩

theorem insert_at {a : Fin (t+1) → V} {e : Trace V C (t+1)}
    (ha : Function.Injective a) (hf : A.product d a e ≠ 0)
    {z : Index V C} (hz : e (Fin.last t) = some z)
    (hm : ∀ j : Fin t, e j.castSucc ≠ none → unpinnedPair z (a j.castSucc))
    (r : Fin (t+1)) :
    (A.finish d (a ∘ move r) (e ∘ move r)).space = (A.finish d a e).space ∧
    A.product d (a ∘ move r) (e ∘ move r) = A.product d a e := by
  induction t generalizing A with
  | zero =>
    have hr : r = Fin.last 0 := by omega
    have he : move r = id := by rw [hr]; exact funext move_last
    rw [he]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [product] at hf
    have ht := ih (A := A.next (a 0) d (e 0)) (a := Fin.tail a) (e := Fin.tail e)
      (ha.comp (Fin.succ_injective _)) (right_ne_zero_of_mul hf) hz
      (fun j => hm j.succ)
    refine Fin.cases ?_ (fun k => ?_) r
    · obtain ⟨hs,hp⟩ := ht 0
      have hz' : Fin.tail e (Fin.last n) = some z := hz
      rw [move_front,move_front,hz'] at hs hp
      have hne : a (Fin.last (n+1)) ≠ a 0 :=
        ha.ne (fun he => by simpa using congrArg Fin.val he)
      rw [move_front,move_front,drop_last,drop_last,hz]
      have hex := front_step (a := Fin.tail a ∘ Fin.castSucc)
        (e := Fin.tail e ∘ Fin.castSucc) (z := z) (d := d) hne
        (left_ne_zero_of_mul hf) (hp.trans_ne (right_ne_zero_of_mul hf)) (hm 0)
      exact ⟨hex.1.trans hs, hex.2.trans (congrArg (_ * ·) hp)⟩
    · obtain ⟨hs,hp⟩ := ht k
      rw [move_tail,move_tail]
      rw [finish,product,Fin.cons_zero,Fin.cons_zero,Fin.tail_cons,Fin.tail_cons]
      exact ⟨hs,congrArg (_ * ·) hp⟩

variable (A) (d) (j : S ↪ V)

/-- A marked trace has positive probability, ends with the base report
or a type 3 pair, and has no positive slot among the previous erasures. -/
def marked (h : Record S V C (t+1)) : Prop :=
  0 < A.mass d (schedule j h) h.2 ∧
  ∃ z, h.2 (Fin.last t) = some z ∧
    (z = Sum.inl () ∨ ∃ c P N, z = Sum.inr (Sum.inr (c,true,P,N))) ∧
    ∀ k : Fin t, h.2 k.castSucc ≠ none → unpinnedPair z (schedule j h k.castSucc)

theorem marked_reorderable (h : Record S V C (t+1)) (hm : A.marked d j h) :
    A.reorderable d j h := by
  obtain ⟨hp,z,hz,_,hn⟩ := hm
  have hf : A.product d (schedule j h) h.2 ≠ 0 := by
    intro he
    simp [history_mass,he] at hp
  refine ⟨hp,fun r => ?_⟩
  exact insert_at (a := schedule j h) (e := h.2)
    (j.injective.comp h.1.injective) hf hz hn r

variable [Fintype S]

/-- A concrete insertion pairing for all feasible marks. The fixed-position
map is injective by deletion of that position. -/
def markedPairing (ht : t < Fintype.card S) :
    Insertion.Pairing {h : Record S V C (t+1) // A.marked d j h}
      (Record S V C (t+1)) (V → C) t :=
  A.pairing d j ht
    (fun r => ⟨fun h => reorder r h.val, (reorder_injective r).comp Subtype.val_injective⟩)
    (fun r h => ((A.marked_reorderable d j h.val h.property).2 r).2.trans
      ((A.marked_reorderable d j h.val h.property).2 (Fin.last t)).2.symm)
    (fun r h => ((A.marked_reorderable d j h.val h.property).2 r).1.trans
      ((A.marked_reorderable d j h.val h.property).2 (Fin.last t)).1.symm)

end Endpoint.History.Frame
