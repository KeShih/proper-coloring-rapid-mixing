import Endpoint.HistoryLoss

/-! # Second-moment bounds for a fixed schedule -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ} (A : Frame V C) (d : C) (F : (V → C) → ℝ)

lemma moment_nonneg : 0 ≤ A.moment F :=
  finE_nonneg _ (fun _ _ => sq_nonneg _)

lemma reportLoss_le (i : V) : A.reportLoss d F i ≤ A.moment F := by
  let b (e : Event V C) := finE (A.next i d e).space (A.update i e F)
  have he (e : Event V C) :
      A.eventMass i e * b e ^ 2 ≤ finE A.space (fun σ => A.prob i e σ * F σ ^ 2) := by
    have hc : finE A.space (fun σ => A.prob i e σ * F σ) = A.eventMass i e * b e := by
      simpa [b] using A.eventMass_mean d F i e (fun _ => 1)
    have hs := finE_nonneg A.space (f := fun σ => A.prob i e σ * (F σ - b e)^2)
      (fun σ _ => mul_nonneg (A.prob_nonneg i e σ) (sq_nonneg _))
    have heq (σ : V → C) : A.prob i e σ * (F σ - b e)^2 =
        A.prob i e σ * F σ ^ 2 - (2 * b e) * (A.prob i e σ * F σ) +
          b e ^ 2 * A.prob i e σ := by ring
    simp only [heq,finE_add,finE_sub,finE_smul] at hs
    rw [hc] at hs
    unfold eventMass at *
    linarith
  rw [reportLoss_eq]
  refine (sub_le_self _ (sq_nonneg _)).trans ((sum_le_sum (fun e _ => he e)).trans_eq ?_)
  unfold moment finE
  rw [← sum_div,sum_comm]
  congr 1
  exact sum_congr rfl fun σ hσ => by rw [← sum_mul,A.prob_sum i hσ,one_mul]

variable (a : Fin t → V) (y : Trace V C t)

lemma branch_linear (g : (V → C) → ℝ) :
    finE A.space (fun σ => A.path d a y σ * (F σ * g (project d a y σ))) =
      finE A.space (fun σ => A.path d a y σ *
        (A.mean d a y F (project d a y σ) * g (project d a y σ))) := by
  unfold finE
  rw [branch_mean,A.branch d a y (fun τ => A.mean d a y F τ * g τ)]

lemma branch_second_le :
    A.mass d a y * (A.finish d a y).moment (A.mean d a y F) ≤
      finE A.space (fun σ => A.path d a y σ * F σ ^ 2) := by
  let U := A.mean d a y F
  have hc := A.branch_linear d F a y U
  have h := finE_mono A.space (f := fun σ =>
    2 * (A.path d a y σ * (F σ * U (project d a y σ))) -
      A.path d a y σ * (U (project d a y σ) * U (project d a y σ)))
    (g := fun σ => A.path d a y σ * F σ ^ 2) (fun σ _ => by
      linarith [mul_nonneg (A.path_nonneg d a y σ) (sq_nonneg (F σ - U (project d a y σ)))])
  rw [finE_sub,finE_smul,hc] at h
  unfold moment
  rw [← posterior]
  simp only [U, sq] at h ⊢
  linarith

lemma branch_second_ge (g : (V → C) → ℝ)
    (hg : ∀ σ, g (project d a y σ) = g σ) :
    finE A.space (fun σ => A.path d a y σ * (F σ ^ 2 - (F σ - g σ) ^ 2)) ≤
      A.mass d a y * (A.finish d a y).moment (A.mean d a y F) := by
  unfold moment
  rw [← posterior]
  have he (σ : V → C) :
      A.path d a y σ * (F σ ^ 2 - (F σ - g σ) ^ 2) =
        2 * (A.path d a y σ * (F σ * g (project d a y σ))) -
          A.path d a y σ * g (project d a y σ) ^ 2 := by rw [hg]; ring
  simp only [he,finE_sub,finE_smul]
  rw [branch_linear,← finE_smul,← finE_sub]
  refine finE_mono _ fun σ _ => ?_
  linarith [mul_nonneg (A.path_nonneg d a y σ)
    (sq_nonneg (A.mean d a y F (project d a y σ) - g (project d a y σ)))]

def retained :=
  ∑ y, A.mass d a y * (A.finish d a y).moment (A.mean d a y F)

lemma retained_nonneg : 0 ≤ A.retained d F a :=
  sum_nonneg fun _ _ => mul_nonneg (A.mass_nonneg _ _ _) (moment_nonneg _ _)

lemma path_sum_finE (f : (V → C) → ℝ) :
    ∑ y, finE A.space (fun σ => A.path d a y σ * f σ) = finE A.space f := by
  unfold finE
  rw [← sum_div,sum_comm]
  congr 1
  exact sum_congr rfl fun σ hσ => by rw [← sum_mul,A.path_sum d a hσ,one_mul]

lemma retained_le : A.retained d F a ≤ A.moment F :=
  (sum_le_sum (fun y _ => A.branch_second_le d F a y)).trans_eq
    (A.path_sum_finE d a (fun σ => F σ ^ 2))

lemma retained_ge (g : (V → C) → ℝ) (hg : ∀ y σ, g (project d a y σ) = g σ) :
    A.moment F - A.retained d F a ≤ finE A.space (fun σ => (F σ - g σ)^2) := by
  rw [sub_le_comm, moment, ← finE_sub, ← A.path_sum_finE d a]
  exact sum_le_sum (fun y _ => A.branch_second_ge d F a y g (hg y))

variable {S : Type*} [Fintype S] (j : S ↪ V)

lemma secondSeq_eq (t : ℕ) : A.secondSeq d j F t =
    ∑ u : Fin t ↪ S, Endpoint.Order.tupleWeight S t * A.retained d F (j ∘ u) := by
  unfold secondSeq ordered
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [retained,mul_sum]
  exact sum_congr rfl fun y _ => mul_assoc _ _ _

lemma secondSeq_le (ht : t ≤ Fintype.card S) : A.secondSeq d j F t ≤ A.moment F := by
  rw [secondSeq_eq]
  refine (sum_le_sum fun (u : Fin t ↪ S) _ => mul_le_mul_of_nonneg_left
    (A.retained_le d F (j ∘ u)) (Endpoint.Order.tuple_nonneg S t)).trans_eq ?_
  rw [← sum_mul, Endpoint.Order.tuple_total S ht,one_mul]

end Endpoint.History.Frame
