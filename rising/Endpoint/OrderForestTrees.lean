import Endpoint.HistoryInsert
import Endpoint.Tree

/-! # Legal tree inversions in the final ordered child -/

open ColoringFiveQuarters Finset Endpoint.Order

namespace Endpoint.History.Frame

open ReportLaw Pinning

noncomputable section

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C)

lemma finish_adj {a : Fin t → V} {e : Trace V C t}
    (h : A.product d a e ≠ 0) (u v : V) :
    (A.finish d a e).graph.Adj u v ↔
      A.graph.Adj u v ∧ ∀ k, e k ≠ none → u ≠ a k ∧ v ≠ a k := by
  induction t generalizing A with
  | zero => simp [finish]
  | succ n ih =>
    rw [product] at h
    rw [finish, ih _ (right_ne_zero_of_mul h)]
    have hf := left_ne_zero_of_mul h
    have he : (A.next (a 0) d (e 0)).graph.Adj u v ↔
        A.graph.Adj u v ∧ (e 0 ≠ none → u ≠ a 0 ∧ v ≠ a 0) := by
      cases hz : e 0 with
      | none => simp [next]
      | some z =>
        rw [hz, factor] at hf
        split at hf
        · next hs => simp [next, hs, erase, Erasure.isolate_adj]
        · contradiction
    rw [he, Fin.forall_fin_succ]
    simp only [Fin.tail_def, and_assoc]

variable (j : S ↪ V)

lemma graph_reorder (h : Record S V C (t+1)) (hm : A.marked d j h) (r : Fin (t+1)) :
    (A.finish d (schedule j (reorder r h)) (reorder r h).2).graph =
      (A.finish d (schedule j h) h.2).graph := by
  have hp : A.product d (schedule j h) h.2 ≠ 0 := by
    intro hz
    have hx := hm.1
    simp [history_mass, hz] at hx
  have hp' := ((A.marked_reorderable d j h hm).2 r).2.trans_ne hp
  apply SimpleGraph.ext
  funext u v
  apply propext
  rw [A.finish_adj d hp', A.finish_adj d hp]
  exact and_congr_right' ((move_bijective r).2.forall
    (p := fun k => h.2 k ≠ none → u ≠ schedule j h k ∧ v ≠ schedule j h k)).symm

def orderTrees (h : Record S V C t) (x : V → C) : Finset (V → C) := by
  classical
  exact (A.childSpace d j h).filter fun y =>
    x ∈ A.childSpace d j h ∧ TreeFlip (A.finish d (schedule j h) h.2).graph univ x y

lemma mem_orderTrees {h : Record S V C t} {x y : V → C} :
    y ∈ A.orderTrees d j h x ↔
      x ∈ A.childSpace d j h ∧ y ∈ A.childSpace d j h ∧
        TreeFlip (A.finish d (schedule j h) h.2).graph univ x y := by
  classical
  simp only [orderTrees, mem_filter]
  tauto

lemma orderTrees_reorder (h : Record S V C (t+1)) (hm : A.marked d j h)
    (r : Fin (t+1)) (x : V → C) :
    A.orderTrees d j (reorder r h) x = A.orderTrees d j h x := by
  ext y
  rw [mem_orderTrees, mem_orderTrees, A.graph_reorder d j h hm r,
    ((A.marked_reorderable d j h hm).2 r).1]

/-- Dead coordinates carry at most one colour. -/
def FixedPins : Prop :=
  ∀ v, ¬ A.live v → ∀ c ∈ A.palette v, ∀ b ∈ A.palette v, c = b

lemma fixed_next (hp : A.FixedPins) (i : V) (e : Event V C) :
    (A.next i d e).FixedPins := by
  cases e with
  | none => exact hp
  | some z =>
    rw [next]
    split
    · intro v hd c hc b hb
      by_cases he : v = i
      · simp [erase, Erasure.lists, he] at hc hb
        exact hc.trans hb.symm
      simp only [erase, Erasure.lists, if_neg he, mem_filter] at hc hb
      by_cases hv : A.live v
      · have h : ¬ (A.graph.Adj i v → ¬ pins z v) := fun h => hd ⟨hv,he,h⟩
        push Not at h
        obtain ⟨ha,w,hw⟩ := h
        have hc' : c = w := by
          simpa [realTests, ha, hw, Erasure.Test.check] using hc.2
        have hb' : b = w := by
          simpa [realTests, ha, hw, Erasure.Test.check] using hb.2
        exact hc'.trans hb'.symm
      · exact hp v hv c hc.1 b hb.1
    · exact hp

lemma fixed_finish (hp : A.FixedPins) (a : Fin t → V) (e : Trace V C t) :
    (A.finish d a e).FixedPins := by
  induction t generalizing A with
  | zero => exact hp
  | succ n ih => exact ih _ (A.fixed_next d hp _ _) _ _

lemma changed_live (hp : A.FixedPins) {h : Record S V C t} {x y : V → C}
    (hx : x ∈ A.childSpace d j h) (hy : y ∈ A.childSpace d j h)
    {v : V} (hv : v ∈ changed univ x y) :
    (A.finish d (schedule j h) h.2).live v := by
  by_contra he
  exact (mem_filter.mp hv).2
    (A.fixed_finish d hp (schedule j h) h.2 v he (x v)
      (((mem_Ω_iff _ _ _).mp hx).1 v) (y v) (((mem_Ω_iff _ _ _).mp hy).1 v))

end

end Endpoint.History.Frame

