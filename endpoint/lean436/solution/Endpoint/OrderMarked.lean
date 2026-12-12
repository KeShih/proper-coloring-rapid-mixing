import Endpoint.HistoryInsert
import Endpoint.OrderMarkedTail

/-! # Order comparison on all feasible marked histories

Use the common exterior mean on small schedules and zero on the others.
On the latter the projection costs at most the original second moment.
-/

namespace Endpoint.Order.Channel

open ColoringFiveQuarters Finset Insertion

noncomputable section

variable {S V C X Y : Type*} [DecidableEq S] [Fintype V] [DecidableEq V] [DecidableEq C]
    [Fintype X] [Fintype Y] {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {j : S ↪ V} {A : Branches S Y X t} (B : Channel G L j A) (f : (V → C) → ℝ)

lemma second_le (u : Fin (t+1) ↪ S) :
    ∑ r, A.mass (u,r) * (A.law (u,r)).second (B.F f (u,r)) ≤ finNormSq (Ω G L) f := by
  have h := Order.split_loss G L (B.k u) f (B.nonneg u) (fun _ => 0)
  have hn : 0 ≤ finE (Ω G L) (fun y =>
      ∑ z, B.k u y z * (f y - posterior G L (B.k u) f z) ^ 2) :=
    finE_nonneg _ fun y hy => sum_nonneg fun z _ => mul_nonneg (B.nonneg u y hy z) (sq_nonneg _)
  simp only [sub_zero] at h
  refine le_trans (le_of_eq ?_) (((le_add_of_nonneg_left hn).trans_eq h).trans_eq ?_)
  · exact (B.integrate u (fun z => B.F f (u,z.1) z.2 ^ 2)).symm
  · refine finE_congr _ fun y hy => ?_
    rw [← sum_mul, B.total u y hy, one_mul, sq]

def reference (a : ℝ) (p : History S Y (t+1)) : X → ℝ :=
  if Small G j a (selected p.1) then B.D f p else fun _ => 0

variable [Fintype S]

lemma reference_common (a : ℝ) (ht : t < Fintype.card S) (r : Fin (t+1)) (p : A.Mark) :
    B.reference f a ((A.pairing ht).put r p) = B.reference f a ((A.pairing ht).last p) := by
  rw [A.last]
  change B.reference f a (reorder r p.val) = _
  simp only [reference, selected_reorder, B.common f r p]

theorem distance_all (ht : t < Fintype.card S)
    (bad : (V → C) → Prop) [DecidablePred bad] {a b : ℝ} {q : ℕ}
    (hq : ∀ v, G.degree v ≤ q) (ha : 0 < a)
    (hshort : ((t+1 : ℕ) : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ Ω G L, ∀ i, i ∈ Set.range j →
      (availCard G L y i : ℝ) < a * q + b → bad y) :
    ∑ p, (A.pairing ht).ord p * ((A.pairing ht).law p).second
        (fun x => B.F f p x - B.reference f (a * q) p x) ≤
      2 * finInner (Ω G L) f (Lop G L f) + finE (Ω G L) (exception bad f) +
        Fintype.card V * Real.exp (-(q : ℝ)) * finNormSq (Ω G L) f := by
  let E := 2 * finInner (Ω G L) f (Lop G L f) + finE (Ω G L) (exception bad f)
  have hE : 0 ≤ E := by
    have h1 : 0 ≤ finInner (Ω G L) f (Lop G L f) := by
      rw [finInner_Lop_eq_sum_normSq]
      exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
    exact add_nonneg (mul_nonneg (by norm_num) h1)
      (finE_nonneg _ fun y _ => exception_nonneg bad f y)
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u : Fin (t+1) ↪ S, (tupleWeight S (t+1) * E +
        (if Small G j (a * q) (selected u) then 0 else tupleWeight S (t+1)) *
          finNormSq (Ω G L) f) := by
      refine sum_le_sum fun u _ => ?_
      simp only [Branches.pairing, mul_assoc, ← mul_sum]
      by_cases hu : Small G j (a * q) (selected u)
      · simp only [reference, if_pos hu, zero_mul, add_zero]
        refine mul_le_mul_of_nonneg_left (B.distance f u bad ?_ hb hab ?_) (tuple_nonneg _ _)
        · intro i
          rw [degree_inside]
          exact hu i
        · intro y hy i hi
          obtain ⟨v,_,rfl⟩ := mem_image.mp hi
          exact hbad y hy (j v) ⟨v,rfl⟩
      · simp only [reference, if_neg hu, sub_zero]
        exact (mul_le_mul_of_nonneg_left (B.second_le f u) (tuple_nonneg _ _)).trans
          (le_add_of_nonneg_left (mul_nonneg (tuple_nonneg _ _) hE))
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, tuple_total S ht, one_mul, ← sum_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (schedule_tail G j hq ha ht hshort) (finNormSq_nonneg _ _)) E

end

end Endpoint.Order.Channel

namespace Endpoint.History.Frame

open ColoringFiveQuarters Finset Insertion Endpoint.Order
open scoped Classical

noncomputable section

variable {S V C : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {t : ℕ}
    (A : Frame V C) (d : C) (j : S ↪ V)

def markedChannel (t : ℕ) :=
  A.observation d j (A.marked (t := t) d j) (A.marked_reorderable d j)

/-- The true finite report experiment, including skipped sites and every
feasible mark, with an explicit error for large selected sets. -/
theorem marked_covariance {U T : Type*} (ht : t < Fintype.card S)
    (P : Forest (Record S V C (t+1)) (V → C) U T t)
    (H : {p : Record S V C (t+1) // A.marked d j p} → (V → C) → ℝ)
    (f : (V → C) → ℝ) (bad : (V → C) → Prop) [DecidablePred bad]
    {a b : ℝ} {q : ℕ} (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a)
    (hshort : ((t+1 : ℕ) : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
      (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y)
    (hp : P.Preserves (A.markedPairing d j ht))
    (hs : P.LocalScore (A.markedPairing d j ht) H)
    (hc : P.Curvature (A.markedPairing d j ht)) :
    let F := (A.markedChannel d j t).F f
    let M := A.markedPairing d j ht
    |M.bracket F H (Fin.last t)| ≤
      √(((Fintype.card S : ℝ) - t) * M.Vnext F / (2 * (t + 1 : ℝ)) * P.L M H) +
      √(4 * ((Fintype.card S : ℝ) - t) *
        (2 * finInner A.space f (Lop A.graph A.palette f) + finE A.space (exception bad f) +
          Fintype.card V * Real.exp (-(q : ℝ)) * finNormSq A.space f) * M.Q H) := by
  let B := A.markedChannel d j t
  exact P.order_averaging (A.markedPairing d j ht) (B.F f) (B.reference f (a * q)) H
    (B.reference_common f (a * q) ht)
    (B.distance_all f ht bad hq ha hshort hb hab hbad) hp hs hc

end
end Endpoint.History.Frame
