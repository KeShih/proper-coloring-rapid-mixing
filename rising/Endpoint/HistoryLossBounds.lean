import Endpoint.HistoryLossProjection
import Endpoint.HistoryLossOmitted

/-! # Error terms in the one-step reveal recurrence -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (F : (V → C) → ℝ) (bad : (V → C) → Prop) [DecidablePred bad]
    {a b E decay : ℝ} {q K : ℕ}

lemma moment_eq : A.moment F = finNormSq A.space F := by
  simp only [moment,finNormSq,finInner,sq]

omit [DecidableEq V] in
private lemma exp_weaken (hdec : decay ≤ 1) :
    Fintype.card V * Real.exp (-(q : ℝ)) * (1 : ℝ) ≤
      Fintype.card V * Real.exp (-decay * q) := by
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_right hdec (Nat.cast_nonneg q)])) (Nat.cast_nonneg _)

lemma projection_budget (hn : finNormSq A.space F = 1) (hdec : decay ≤ 1)
    (hK : 2 ≤ K)
    (hE : finInner A.space F (Lop A.graph A.palette F) + finE A.space (exception bad F) +
      Fintype.card V * Real.exp (-decay * q) ≤ E) :
    2 * finInner A.space F (Lop A.graph A.palette F) + finE A.space (exception bad F) +
        Fintype.card V * Real.exp (-(q : ℝ)) * A.moment F ≤ K * E := by
  have he : 0 ≤ finInner A.space F (Lop A.graph A.palette F) := by
    rw [space,finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  have hbad : 0 ≤ finE A.space (exception bad F) :=
    finE_nonneg _ fun y _ => exception_nonneg bad F y
  have hex : 0 ≤ (Fintype.card V : ℝ) * Real.exp (-decay * q) := by positivity
  have hpos := (add_nonneg (add_nonneg he hbad) hex).trans hE
  rw [moment_eq,hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ K by exact_mod_cast hK) hpos)
  linarith [exp_weaken (V := V) (q := q) hdec]

/-- All terms are evaluated under the same ordered experiment. The bound is
uniform over choices of the exception event containing the low-palette set. -/
theorem one_step_losses (ht : t < Fintype.card S)
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a)
    (hshort : ((t+1 : ℕ) : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
      (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y)
    (hn : finNormSq A.space F = 1) (hdec : decay ≤ 1) (hK : 2 ≤ K)
    (hE : finInner A.space F (Lop A.graph A.palette F) + finE A.space (exception bad F) +
      Fintype.card V * Real.exp (-decay * q) ≤ E) :
    let good := fun h : Record S V C t => Small A.graph j (a * q) (selected h.1)
    let projection := A.secondSeq d j F t - A.secondSeq d j F (t+1)
    let omitted := A.selectedSum d j F (fun h => ¬ good h) / ((Fintype.card S : ℝ) - t)
    projection ≤ K * E ∧ omitted ≤ Fintype.card V * Real.exp (-decay * q) ∧
      A.varianceSeq d j F t - A.varianceSeq d j F (t+1) =
        A.selectedSum d j F good / ((Fintype.card S : ℝ) - t) + projection + omitted := by
  refine ⟨(A.projection_step d j F bad ht hq ha hshort hb hab hbad).trans
    (A.projection_budget F bad hn hdec hK hE), ?_, A.split_decomposition d j F ht _⟩
  have hu : (t : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S := by
    exact le_trans (Nat.cast_le.mpr (Nat.le_succ t)) hshort
  refine (A.omitted_le d j F ht hq ha hu).trans ?_
  rw [moment_eq,hn]
  exact exp_weaken hdec

omit [DecidableEq S] in
lemma varianceSeq_initial (h0 : finE A.space F = 0) (hn : finNormSq A.space F = 1) :
    A.varianceSeq d j F 0 = 1 := by
  have hne : A.space.Nonempty := by
    by_contra h
    simp [finNormSq,finInner,finE,not_nonempty_iff_eq_empty.mp h] at hn
  have hs : A.spread F = 1 := by simp [spread,moment_eq,hn,h0]
  simpa only [varianceSeq,ordered,endFrame,endMean,finish,mean,hs,mul_one] using
    (A.ord_sum d j (Nat.zero_le _) hne)

end Endpoint.History.Frame
