import Endpoint.HistoryInsert

/-! # Charging untested slots to the spare of surviving vertices -/

open Finset Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame
open Erasure ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

def credit (i : V) (e : Event V C) (v : V) : ℝ :=
  match e with
  | none => 0
  | some z => if A.graph.Adj i v ∧ tests z v = .any then 1 else 0

def charge (h : Record S V C t) (r : Fin t) (v : V) : ℝ :=
  A.credit (schedule j h r) (h.2 r) v

def initialSpare (v : V) : ℝ := ((A.palette v).card - A.graph.degree v : ℕ)

def spare (h : Record S V C t) (r : Fin (t+1)) (v : V) : ℝ :=
  A.initialSpare v + ∑ k : Fin t, if k.val < r.val then A.charge j h k v else 0

lemma charge_nonneg (h : Record S V C t) (r : Fin t) (v : V) : 0 ≤ A.charge j h r v := by
  unfold charge credit
  split
  · exact le_rfl
  · split <;> norm_num

lemma charge_reorder (h : Record S V C (t+1)) (r : Fin (t+1)) (v : V) :
    A.charge j (reorder r h) r v = A.charge j h (Fin.last t) v := by
  simp [charge,schedule,reorder]

lemma spare_zero (h : Record S V C t) (v : V) : A.spare j h 0 v = A.initialSpare v := by
  simp [spare]

lemma spare_succ (h : Record S V C t) (r : Fin t) (v : V) :
    A.spare j h r.succ v = A.spare j h r.castSucc v + A.charge j h r v := by
  unfold spare
  rw [add_assoc]
  congr 1
  have he (k : Fin t) :
      (if k.val < r.succ.val then A.charge j h k v else 0) =
      (if k.val < r.castSucc.val then A.charge j h k v else 0) +
        if k = r then A.charge j h k v else 0 := by
    by_cases hkr : k = r
    · simp [hkr]
    · have he : k.val < r.succ.val ↔ k.val < r.castSucc.val := by
        simp only [Fin.val_succ,Fin.val_castSucc]
        omega
      simp only [he,if_neg hkr,add_zero]
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

lemma spare_pos (h : Record S V C t) (r : Fin (t+1)) (v : V)
    (hp : A.graph.degree v < (A.palette v).card) : 0 < A.spare j h r v := by
  apply add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp))
  apply sum_nonneg
  intro k _
  split
  · exact A.charge_nonneg j h k v
  · exact le_rfl

lemma spare_last (h : Record S V C t) (v : V) :
    A.spare j h (Fin.last t) v = A.initialSpare v + ∑ k, A.charge j h k v := by
  simp [spare]

lemma live_positive {v : V} (h : A.live v) : A.graph.degree v < (A.palette v).card :=
  ReportLaw.spare (A.original v) (A.memo v) A.graph A.palette v
    (A.slack v) (A.sub v) (A.legal v h)

lemma live_before {i v : V} {e : Event V C} (h : (A.next i d e).live v) : A.live v := by
  cases e with
  | none => exact h
  | some z =>
    rw [next] at h
    split at h
    · exact h.1
    · exact h

lemma live_start (a : Fin t → V) (y : Trace V C t) {v : V}
    (h : (A.finish d a y).live v) : A.live v := by
  induction t generalizing A with
  | zero => exact h
  | succ n ih =>
    exact A.live_before d (i := a 0) (e := y 0) (ih _ (Fin.tail a) (Fin.tail y) h)

lemma step_gain {i v : V} {e : Event V C} (hf : A.factor i e ≠ 0)
    (h : (A.next i d e).live v) :
    A.initialSpare v + A.credit i e v ≤ (A.next i d e).initialSpare v := by
  cases e with
  | none => simp [next,credit]
  | some z =>
    obtain ⟨hi,hz⟩ := factor_some hf
    rw [next,dif_pos ⟨hi,hz⟩] at h ⊢
    have hl := A.live_positive h.1
    let k := (A.palette v).card - A.graph.degree v
    have hk : A.graph.degree v + k ≤ (A.palette v).card := by unfold k; omega
    let B := A.erase i d z hz
    change (k : ℝ) + _ ≤ (((B.palette v).card - B.graph.degree v : ℕ) : ℝ)
    rw [credit]
    split
    · rename_i hc
      have hg : B.graph.degree v + (k + 1) ≤ (B.palette v).card :=
        spare_gain A.graph A.palette i d (realTests A.graph i z) hc.1.symm
          (fun c _ => by simp [realTests,hc.1,hc.2,Test.check]) hk
      exact_mod_cast (show k + 1 ≤ (B.palette v).card - B.graph.degree v by omega)
    · have hg : B.graph.degree v + k ≤ (B.palette v).card := by
        by_cases ha : A.graph.Adj i v
        · obtain ⟨σ,_,hp⟩ := hz
          exact survivor_spare (A.original i) (A.memo i) A.graph A.palette i d hp
            h.2.1 (h.2.2 ha) hk
        · exact spare_preserved A.graph A.palette i d (realTests A.graph i z)
            h.2.1 (.inl (fun c _ => by simp [realTests,ha])) hk
      rw [add_zero]
      exact_mod_cast (show k ≤ (B.palette v).card - B.graph.degree v by omega)

/-- Distinctness of scheduled sites keeps the edge to the later center
unchanged as long as the charged vertex survives. -/
lemma credit_tail {i v : V} {e : Event V C} (h : (A.next i d e).live v)
    {k : V} (hk : k ≠ i) (z : Event V C) :
    A.credit k z v = (A.next i d e).credit k z v := by
  cases e with
  | none => rfl
  | some y =>
    rw [next] at h ⊢
    split
    · rename_i hy
      rw [dif_pos hy] at h
      have hv : v ≠ i := h.2.1
      cases z <;> simp [credit,erase,isolate_adj,hk,hv]
    · rfl

theorem accumulated (a : Fin t → V) (y : Trace V C t) (v : V)
    (ha : Function.Injective a) (hf : A.product d a y ≠ 0) (hv : (A.finish d a y).live v) :
    A.initialSpare v + ∑ k, A.credit (a k) (y k) v ≤ (A.finish d a y).initialSpare v := by
  induction t generalizing A with
  | zero => simp [finish]
  | succ n ih =>
    let B := A.next (a 0) d (y 0)
    rw [finish] at hv ⊢
    rw [product] at hf
    have hb := B.live_start d (Fin.tail a) (Fin.tail y) hv
    have hstep := A.step_gain d (i := a 0) (e := y 0) (left_ne_zero_of_mul hf) hb
    have htail := ih B (Fin.tail a) (Fin.tail y) (ha.comp (Fin.succ_injective _))
      (right_ne_zero_of_mul hf) hv
    rw [Fin.sum_univ_succ,← add_assoc]
    refine le_trans (add_le_add hstep (le_of_eq ?_)) htail
    exact sum_congr rfl fun k _ => A.credit_tail d (i := a 0) (e := y 0) hb
      (ha.ne (Fin.succ_ne_zero k)) _

theorem spare_last_le (h : Record S V C t) (v : V)
    (hm : 0 < A.mass d (schedule j h) h.2)
    (hv : (A.finish d (schedule j h) h.2).live v) :
    A.spare j h (Fin.last t) v ≤
      ((A.finish d (schedule j h) h.2).palette v).card -
        ((A.finish d (schedule j h) h.2).graph.degree v : ℝ) := by
  have hf : A.product d (schedule j h) h.2 ≠ 0 := by
    intro hf
    simp [history_mass,hf] at hm
  have hb := (A.finish d (schedule j h) h.2).live_positive hv
  rw [spare_last, ← Nat.cast_sub hb.le]
  exact A.accumulated d _ _ v (j.injective.comp h.1.injective) hf hv

end Endpoint.History.Frame
