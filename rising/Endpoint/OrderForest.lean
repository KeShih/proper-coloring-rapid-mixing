import Endpoint.OrderForestTrees
import Endpoint.HistorySpare

/-! # The common-child forest for marked erasure histories -/

open ColoringFiveQuarters Finset Endpoint.Order

namespace Endpoint.History.Frame

open Pinning Insertion

noncomputable section

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

/-- At a feasible history the charge counts the untested neighbours
of each erased centre. On padded histories the charges vanish and
each live vertex uses only its first spare. -/
def orderForest (t : ℕ) : Forest (Record S V C (t+1)) (V → C) V (V → C) t where
  trees := A.orderTrees d j
  nodes _ := changed univ
  flip _ _ y := y
  charge h r v := if 0 < A.mass d (schedule j h) h.2 then A.charge j h r v else 0
  spare h k v := if 0 < A.mass d (schedule j h) h.2 then A.spare j h k v else 1
  nonneg h r v := by
    split
    · exact A.charge_nonneg j h r v
    · exact le_rfl
  initial h _ _ _ v _ := by
    split
    · rw [spare_zero]
      unfold initialSpare
      positivity
    · norm_num
  gain h _ _ _ r v _ := by
    by_cases hm : 0 < A.mass d (schedule j h) h.2
    · simp only [if_pos hm, A.spare_succ, add_sub_cancel_left]
      exact le_rfl
    · simp [hm]

lemma mass_reorder (h : Record S V C (t+1)) (hm : A.marked d j h) (r : Fin (t+1)) :
    A.mass d (schedule j (reorder r h)) (reorder r h).2 = A.mass d (schedule j h) h.2 := by
  obtain ⟨hs,hp⟩ := (A.marked_reorderable d j h hm).2 r
  unfold childSpace at hs
  rw [history_mass, history_mass, hs, hp]

lemma order_k (h : Record S V C (t+1)) (hm : A.marked d j h)
    (r : Fin (t+1)) (x y : V → C) :
    (A.orderForest d j t).k (reorder r h) r x y =
      ∑ v ∈ changed univ x y, A.charge j h (Fin.last t) v := by
  simp only [Forest.k, orderForest, A.mass_reorder d j h hm r, if_pos hm.1,
    A.charge_reorder]

variable [Fintype S]

lemma order_preserves (ht : t < Fintype.card S) :
    (A.orderForest d j t).Preserves (A.markedPairing d j ht) := by
  constructor
  · intro r p x
    change A.orderTrees d j (reorder r p.val) x =
      A.orderTrees d j (reorder (Fin.last t) p.val) x
    rw [reorder_last, A.orderTrees_reorder d j p.val p.property r]
  · intros
    rfl
  · intro r p x y _
    exact (A.order_k d j p.val p.property r x y).trans
      (A.order_k d j p.val p.property (Fin.last t) x y).symm

omit [Fintype S] in
theorem order_sigma (hp : A.FixedPins) {h : Record S V C (t+1)} {x y : V → C}
    (hxy : y ∈ A.orderTrees d j h x) :
    0 < (A.orderForest d j t).sigma h x y ∧
      (A.orderForest d j t).sigma h x y ≤
        ∑ v ∈ changed univ x y, (((A.finish d (schedule j h) h.2).palette v).card -
          ((A.finish d (schedule j h) h.2).graph.degree v : ℝ)) := by
  obtain ⟨hx,hy,hflip⟩ := (A.mem_orderTrees d j).mp hxy
  have hne : (changed univ x y).Nonempty := by
    obtain ⟨v⟩ := hflip.1.connected.nonempty
    exact ⟨v.val,v.property⟩
  constructor
  · refine sum_pos (fun v hv => ?_) hne
    have hl := A.changed_live d j hp hx hy hv
    have hv' := A.live_positive (A.live_start d _ _ hl)
    simp only [orderForest]
    split
    · exact A.spare_pos j h _ v hv'
    · exact zero_lt_one
  · refine sum_le_sum fun v hv => ?_
    have hl := A.changed_live d j hp hx hy hv
    simp only [orderForest]
    split
    · next hm => exact A.spare_last_le d j h v hm hl
    · have h₁ := (A.finish d (schedule j h) h.2).live_positive hl
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast h₁

end

end Endpoint.History.Frame

