import Endpoint.HistoryCovFamily
import Endpoint.ScoreExceptional

/-! # Original colorings conditioned on a history and a residual assignment -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open Masks

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}

section Branch

variable (A : Frame V C) (d : C) (a : Fin t → V) (y : Trace V C t)
  (hm : 0 < A.mass d a y)

def backKernel (x : ↥(A.finish d a y).space) (σ : ↥A.space) : ℝ :=
  (if project d a y σ.val = x.val then A.path d a y σ.val else 0) / A.product d a y

lemma backKernel_support (x : ↥(A.finish d a y).space) (σ : ↥A.space)
    (h : A.backKernel d a y x σ ≠ 0) :
    A.path d a y σ.val ≠ 0 ∧ project d a y σ.val = x.val := by
  unfold backKernel at h
  split at h
  · rename_i he
    exact ⟨fun h0 => h (by rw [h0, zero_div]), he⟩
  exact (h (zero_div _)).elim

include hm

lemma product_positive : 0 < A.product d a y := by
  rw [history_mass] at hm
  by_contra! hn
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) hm

lemma backKernel_nonneg (x : ↥(A.finish d a y).space) (σ : ↥A.space) :
    0 ≤ A.backKernel d a y x σ := by
  unfold backKernel
  split
  · exact div_nonneg (A.path_nonneg ..) (A.product_positive d a y hm).le
  exact le_of_eq (zero_div _).symm

theorem backKernel_mean (x : ↥(A.finish d a y).space) (f : (V → C) → ℝ) :
    avg (A.backKernel d a y x) (fun σ => f σ.val) = A.mean d a y f x.val := by
  have h := A.branch_mean d a y f (fun z => if z = x.val then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos x.property] at h
  simp only [avg, backKernel, div_mul_eq_mul_div, ite_mul, zero_mul, ← sum_div]
  rw [← sum_coe_sort] at h
  exact (div_eq_iff (A.product_positive d a y hm).ne').mpr (h.trans (mul_comm ..))

lemma backKernel_sum (x : ↥(A.finish d a y).space) :
    ∑ σ, A.backKernel d a y x σ = 1 := by
  have h := A.branch d a y (fun z => if z = x.val then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos x.property] at h
  simp only [backKernel, ← sum_div]
  rw [← sum_coe_sort] at h
  exact (div_eq_iff (A.product_positive d a y hm).ne').mpr (by simpa using h)

end Branch

namespace Draws

variable {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ)
  (bad : (V → C) → Prop) [DecidablePred bad]

local notation "I" => (A.Chosen d j good)

def IrregularBad : Prop :=
  ∀ (w : I) x, ¬ (P.raw f w).regular x →
    ∀ σ ∈ A.space, A.path d (schedule j w.val.1) w.val.1.2 σ ≠ 0 →
      project d (schedule j w.val.1) w.val.1.2 σ = x.val → bad σ

variable (hirr : P.IrregularBad f bad)

def historyLift (w : I) : (P.raw f w).Lift ↥A.space where
  kernel := A.backKernel d (schedule j w.val.1) w.val.1.2
  nonneg := A.backKernel_nonneg d _ _ w.property.2.1
  normalized := A.backKernel_sum d _ _ w.property.2.1
  f σ := f σ.val
  bad σ := decide (bad σ.val)
  expectation x := (A.backKernel_mean d _ _ w.property.2.1 x f).symm
  irregular x hr σ h := by
    obtain ⟨hp,he⟩ := A.backKernel_support d _ _ x σ h
    exact decide_eq_true (hirr w x hr σ.val σ.property hp he)

omit [Fintype S] [DecidableEq S] in
theorem historyLift_cost (w : I) :
    avg (P.raw f w).μ (P.historyLift f bad hirr w).badCost =
      finE (A.endFrame d j w.val.1).space (A.endMean d j (Order.exception bad f) w.val.1) := by
  let b := A.endFrame d j w.val.1
  have hc (x : ↥b.space) : (P.historyLift f bad hirr w).badCost x =
      A.endMean d j (Order.exception bad f) w.val.1 x.val := by
    refine Eq.trans ?_ (A.backKernel_mean d (schedule j w.val.1) w.val.1.2
      w.property.2.1 x (Order.exception bad f))
    simp only [Parent.Lift.badCost,historyLift,Order.exception,decide_eq_true_eq]
  have hu (x : ↥b.space) : (P.raw f w).μ x = 1 / (b.space.card : ℝ) := rfl
  change avg (P.raw f w).μ (P.historyLift f bad hirr w).badCost =
    finE b.space (A.endMean d j (Order.exception bad f) w.val.1)
  simp only [avg, hu, hc, ← mul_sum, sum_coe_sort, finE, div_eq_inv_mul, mul_one]
  rfl

omit [DecidableEq S] in
theorem historyLift_joint (w : I) :
    A.ord d j w.val.1 * avg (P.raw f w).μ (P.historyLift f bad hirr w).badCost =
      finE A.space (fun σ => A.joint d j w.val.1 σ * Order.exception bad f σ) := by
  rw [P.historyLift_cost]
  have h := A.joint_mean d j w.val.1 (Order.exception bad f) (fun _ => 1)
  have he : (A.childSpace d j w.val.1).Nonempty := inhabited_frame w
  simp only [mul_one,childLaw,padded_mean _ _ he] at h
  exact h.symm

theorem historyLift_le (ht : t ≤ Fintype.card S) :
    avg (A.parentWeight d j good) (fun w =>
      avg (P.raw f w).μ (P.historyLift f bad hirr w).badCost) ≤
        (Fintype.card S : ℝ) * finE A.space (Order.exception bad f) := by
  let m := (Fintype.card S : ℝ)
  let g := Order.exception bad f
  let G := fun h : Record S V C t => finE A.space (fun σ => A.joint d j h σ * g σ)
  have hG (h : Record S V C t) : 0 ≤ G h :=
    finE_nonneg _ fun σ _ => mul_nonneg (A.joint_nonneg d j h σ)
      (Order.exception_nonneg bad f σ)
  have htotal : ∑ h, G h = finE A.space g := by
    unfold G finE
    rw [← sum_div,sum_comm]
    exact congrArg (· / _) (sum_congr rfl fun σ hσ => by
      rw [← sum_mul,A.joint_sum d j ht hσ,one_mul])
  rw [A.sum_chosen]
  refine le_trans (b := ∑ h, m * G h) ?_ (by rw [← mul_sum,htotal])
  refine sum_le_sum fun h _ => ?_
  calc
    _ ≤ ∑ _i : Free h, G h := by
      refine sum_le_sum fun i _ => ?_
      split
      · rename_i hw
        exact (P.historyLift_joint f bad hirr ⟨⟨h,i⟩,hw⟩).le
      · exact hG h
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Fintype.card_le_of_injective (fun i : Free h => i.val) Subtype.val_injective)) (hG h)

end Draws
end Endpoint.History.Frame
end
