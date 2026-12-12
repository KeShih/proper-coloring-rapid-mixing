import Endpoint.HistoryLossMoment
import Endpoint.OrderMarkedTail
import Endpoint.OrderProjection

/-! # Projection loss for histories of every length -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (F : (V → C) → ℝ) (bad : (V → C) → Prop) [DecidablePred bad]
    {a b : ℝ} {q : ℕ}

omit [Fintype S] in
lemma retained_small (u : Fin t ↪ S) (hu : Order.Small A.graph j (a * q) (Order.selected u))
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
      (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y) :
    A.moment F - A.retained d F (j ∘ u) ≤
      2 * finInner A.space F (Lop A.graph A.palette F) + finE A.space (Order.exception bad F) := by
  let s := (Order.selected u).image j
  refine (A.retained_ge d F (j ∘ u) (Order.project A.graph A.palette s F) ?_).trans
    (Order.projection A.graph A.palette s F bad ?_ hb hab ?_)
  · intro y σ
    apply Order.project_eq
    intro v hv
    apply Frame.exterior
    intro k hk
    exact hv (mem_image.mpr ⟨u k,mem_image.mpr ⟨k, mem_univ _, rfl⟩, hk⟩)
  · intro i
    rw [Order.degree_inside]
    exact hu i
  · intro y hy i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp hi
    exact hbad y hy (j v) ⟨v,rfl⟩

/-- The whole decrease from the initial second moment is controlled at
each time. Large schedules are charged only their original second moment. -/
theorem projection_total (ht : t ≤ Fintype.card S)
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a)
    (hshort : (t : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
      (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y) :
    A.moment F - A.secondSeq d j F t ≤
      2 * finInner A.space F (Lop A.graph A.palette F) + finE A.space (Order.exception bad F) +
        Fintype.card V * Real.exp (-(q : ℝ)) * A.moment F := by
  let E := 2 * finInner A.space F (Lop A.graph A.palette F) + finE A.space (Order.exception bad F)
  have hE : 0 ≤ E := by
    have h : 0 ≤ finInner A.space F (Lop A.graph A.palette F) := by
      rw [space, finInner_Lop_eq_sum_normSq]
      exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
    exact add_nonneg (mul_nonneg (by norm_num) h)
      (finE_nonneg _ fun y _ => Order.exception_nonneg bad F y)
  rw [secondSeq_eq]
  calc
    _ = ∑ u : Fin t ↪ S, Order.tupleWeight S t * (A.moment F - A.retained d F (j ∘ u)) := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, Order.tuple_total S ht, one_mul]
    _ ≤ ∑ u : Fin t ↪ S, Order.tupleWeight S t * E +
          ∑ u : Fin t ↪ S, (if Order.Small A.graph j (a * q) (Order.selected u)
            then 0 else Order.tupleWeight S t) * A.moment F := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      split
      · next h =>
        rw [zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_left (A.retained_small d j F bad u h hb hab hbad)
          (Order.tuple_nonneg _ _)
      · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (A.retained_nonneg d F (j ∘ u)))
          (Order.tuple_nonneg _ _)).trans (le_add_of_nonneg_left
            (mul_nonneg (Order.tuple_nonneg _ _) hE))
    _ ≤ _ := by
      rw [← sum_mul,Order.tuple_total S ht,one_mul,← sum_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (Order.schedule_tail A.graph j hq ha ht hshort) (A.moment_nonneg F)) E

theorem projection_step (ht : t < Fintype.card S)
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a)
    (hshort : ((t+1 : ℕ) : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
      (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y) :
    A.secondSeq d j F t - A.secondSeq d j F (t+1) ≤
      2 * finInner A.space F (Lop A.graph A.palette F) + finE A.space (Order.exception bad F) +
        Fintype.card V * Real.exp (-(q : ℝ)) * A.moment F :=
  (sub_le_sub (A.secondSeq_le d F j ht.le) le_rfl).trans
    (A.projection_total d j F bad ht hq ha hshort hb hab hbad)

end Endpoint.History.Frame
