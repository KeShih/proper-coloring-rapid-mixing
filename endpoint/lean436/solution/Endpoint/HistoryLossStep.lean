import Endpoint.HistoryLossAppend

/-! # One-step variance loss for the concrete erasure law -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (A : Frame V C) (d : C) (F : (V → C) → ℝ) (i : V)

def moment := finE A.space (fun σ => F σ ^ 2)

def spread := A.moment F - finE A.space F ^ 2

def reportLoss := ∑ e, A.eventMass i e *
  (finE (A.next i d e).space (A.update i e F) - finE A.space F) ^ 2

def projectionLoss := A.moment F -
  ∑ e, A.eventMass i e * (A.next i d e).moment (A.update i e F)

lemma eventMass_nonneg (e : Event V C) : 0 ≤ A.eventMass i e :=
  finE_nonneg _ fun _ _ => A.prob_nonneg _ _ _

lemma reportLoss_nonneg : 0 ≤ A.reportLoss d F i :=
  sum_nonneg fun e _ => mul_nonneg (A.eventMass_nonneg i e) (sq_nonneg _)

lemma eventMass_sum (hn : A.space.Nonempty) : ∑ e, A.eventMass i e = 1 := by
  unfold eventMass finE
  rw [← sum_div,sum_comm,sum_congr rfl (fun σ hσ => A.prob_sum i hσ)]
  simp [Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne']

lemma eventMass_push (e : Event V C) (g : (V → C) → ℝ) :
    finE A.space (fun σ => A.prob i e σ * g (outcome i d e σ)) =
      A.eventMass i e * finE (A.next i d e).space g := by
  simpa [path,project,finish,mass,eventMass] using
    A.posterior d (fun _ : Fin 1 => i) (fun _ => e) g

lemma eventMass_mean (e : Event V C) (g : (V → C) → ℝ) :
    finE A.space (fun σ => A.prob i e σ * (F σ * g (outcome i d e σ))) =
      A.eventMass i e * finE (A.next i d e).space (fun τ => A.update i e F τ * g τ) := by
  rw [← eventMass_push,finE,finE,push_mean]
  rw [A.push i d e (fun τ => A.update i e F τ * g τ)]

lemma sum_child_mean :
    ∑ e, A.eventMass i e * finE (A.next i d e).space (A.update i e F) = finE A.space F := by
  have he (e : Event V C) :
      A.eventMass i e * finE (A.next i d e).space (A.update i e F) =
        finE A.space (fun σ => A.prob i e σ * F σ) := by
    simpa using (A.eventMass_mean d F i e (fun _ => 1)).symm
  simp only [he]
  unfold finE
  rw [← sum_div,sum_comm]
  congr 1
  exact sum_congr rfl fun σ hσ => by rw [← sum_mul,A.prob_sum i hσ,one_mul]

lemma reportLoss_eq :
    A.reportLoss d F i =
      (∑ e, A.eventMass i e * finE (A.next i d e).space (A.update i e F) ^ 2) -
        finE A.space F ^ 2 := by
  by_cases hn : A.space.Nonempty
  · have h (e : Event V C) (b : ℝ) :
        A.eventMass i e * (b - finE A.space F) ^ 2 =
          A.eventMass i e * b ^ 2 - A.eventMass i e * b * (2 * finE A.space F) +
            A.eventMass i e * finE A.space F ^ 2 := by ring
    unfold reportLoss
    simp_rw [h]
    rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
      A.eventMass_sum i hn,A.sum_child_mean]
    ring
  · simp [reportLoss,eventMass,finE, not_nonempty_iff_eq_empty.mp hn]

/-- The two contributions to the variance decrease, conditional on the
scheduled center. -/
theorem step_decomposition :
    A.spread F - (∑ e, A.eventMass i e * (A.next i d e).spread (A.update i e F)) =
      A.reportLoss d F i + A.projectionLoss d F i := by
  rw [reportLoss_eq]
  simp only [spread,projectionLoss,mul_sub,sum_sub_distrib]
  ring

end Endpoint.History.Frame
