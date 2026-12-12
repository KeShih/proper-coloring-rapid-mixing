import Endpoint.HistoryLossBounds

/-! # Terminal projection losses in the original coloring space -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (F : (V → C) → ℝ)
  (h : Record S V C t)

def jointError :=
  finE A.space fun σ => A.joint d j h σ *
    (F σ - A.endMean d j F h (project d (schedule j h) h.2 σ)) ^ 2

def historyError := A.jointError d j F h / A.ord d j h

lemma jointError_nonneg : 0 ≤ A.jointError d j F h :=
  finE_nonneg _ fun σ _ => mul_nonneg (A.joint_nonneg d j h σ) (sq_nonneg _)

lemma historyError_nonneg : 0 ≤ A.historyError d j F h :=
  div_nonneg (A.jointError_nonneg d j F h) (A.ord_nonneg d j h)

/-- Histories of zero mass have zero joint loss, including when their
conditional law was padded by a point mass. -/
theorem historyError_weight :
    A.ord d j h * A.historyError d j F h = A.jointError d j F h := by
  by_cases he : A.ord d j h = 0
  · rw [he,zero_mul]
    have hz : finE A.space (A.joint d j h) = 0 := by
      simpa only [he,zero_mul,mul_one] using A.joint_posterior d j h (fun _ => 1)
    unfold jointError finE
    rw [sum_eq_zero,zero_div]
    intro σ hσ
    have hz' : ∑ τ ∈ A.space, A.joint d j h τ = 0 := by
      have hn := (Nat.cast_pos (α := ℝ)).mpr (card_pos.mpr (show A.space.Nonempty from ⟨σ,hσ⟩))
      exact (div_eq_zero_iff.mp hz).resolve_right hn.ne'
    have hi := single_le_sum (f := A.joint d j h)
      (fun τ _ => A.joint_nonneg d j h τ) hσ
    rw [le_antisymm (hi.trans_eq hz') (A.joint_nonneg d j h σ),zero_mul]
  exact mul_div_cancel₀ _ he

omit [Fintype S] in
private lemma error_split (a : Fin t → V) (y : Trace V C t) :
    finE A.space (fun σ => A.path d a y σ *
        (F σ - A.mean d a y F (project d a y σ)) ^ 2) =
      finE A.space (fun σ => A.path d a y σ * F σ ^ 2) -
        A.mass d a y * (A.finish d a y).moment (A.mean d a y F) := by
  let U := A.mean d a y F
  let X := fun σ => U (project d a y σ)
  have he (σ : V → C) :
      A.path d a y σ * (F σ - A.mean d a y F (project d a y σ)) ^ 2 =
        A.path d a y σ * F σ ^ 2 - 2 * (A.path d a y σ * (F σ * X σ)) +
          A.path d a y σ * (X σ * X σ) := by unfold X U; ring
  simp only [he,finE_add,finE_sub,finE_smul]
  unfold X moment
  rw [branch_linear,← posterior]
  simp only [sq,U]
  ring

lemma jointError_eq :
    A.jointError d j F h = finE A.space (fun σ => A.joint d j h σ * F σ ^ 2) -
      A.ord d j h * (A.endFrame d j h).moment (A.endMean d j F h) := by
  unfold jointError endMean endFrame joint ord
  simp only [mul_assoc, finE_smul, error_split, mul_sub]

theorem historyError_sum (ht : t ≤ Fintype.card S) :
    ∑ h : Record S V C t, A.ord d j h * A.historyError d j F h =
      A.moment F - A.secondSeq d j F t := by
  simp only [historyError_weight,jointError_eq,sum_sub_distrib,secondSeq,ordered]
  congr 1
  unfold moment finE
  rw [← sum_div,sum_comm]
  congr 1
  exact sum_congr rfl fun σ hσ => by rw [← sum_mul,A.joint_sum d j ht hσ,one_mul]

variable [DecidableEq S]

/-- The weighted history error uses the same budget as the one-step projection. -/
theorem terminal_projection (ht : t ≤ Fintype.card S)
    (bad : (V → C) → Prop) [DecidablePred bad] {q K : ℕ} {a b decay E : ℝ}
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a)
    (hshort : (t : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hb : 2 ≤ b) (hab : 2 * (a * q) ≤ b)
    (hbad : ∀ y ∈ A.space, ∀ i, i ∈ Set.range j →
      (availCard A.graph A.palette y i : ℝ) < a * q + b → bad y)
    (hn : finNormSq A.space F = 1) (hdec : decay ≤ 1) (hK : 2 ≤ K)
    (hE : finInner A.space F (Lop A.graph A.palette F) + finE A.space (Order.exception bad F) +
      Fintype.card V * Real.exp (-decay * q) ≤ E) :
    ∑ h : Record S V C t, A.ord d j h * A.historyError d j F h ≤ K * E := by
  rw [historyError_sum _ _ _ _ ht]
  exact (A.projection_total d j F bad ht hq ha hshort hb hab hbad).trans
    (A.projection_budget F bad hn hdec hK hE)

end Endpoint.History.Frame
