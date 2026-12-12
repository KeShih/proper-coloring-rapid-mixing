import Endpoint.HistoryLaw

/-! # Posterior observables along an erasure schedule -/

open Finset ColoringFiveQuarters

noncomputable section

namespace Endpoint.History.Frame

open ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t : ℕ} (A : Frame V C) (i : V) (d : C)

def update : Event V C → ((V → C) → ℝ) → ((V → C) → ℝ)
  | none => id
  | some _ => Pv A.graph A.palette i

lemma push_mean (e : Event V C) (F g : (V → C) → ℝ) :
    ∑ σ ∈ A.space, A.prob i e σ * (F σ * g (outcome i d e σ)) =
      A.factor i e * ∑ τ ∈ (A.next i d e).space, A.update i e F τ * g τ := by
  cases e with
  | none => simp [prob, factor, outcome, next, update, mul_sum]
  | some y =>
    by_cases h : A.live i ∧ A.possible i y
    · obtain ⟨σ,_,hσ⟩ := h.2
      have hw := (passes_virtual (A.original i) (A.memo i) A.graph A.palette i hσ).1
      simp only [prob,if_pos h.1,likelihood,chance,outcome,factor,if_pos h,next,dif_pos h,
        ← hw,update]
      unfold space
      rw [Erasure.lift_sum A.graph A.palette i d (realTests A.graph i y)
        (gated (A.original i) (A.memo i) A.graph i y)
        (fun σ => F σ * g (Erasure.project i d σ))]
      congr 1
      refine sum_congr rfl fun τ hτ => ?_
      unfold Pv
      simp only [Erasure.project_lift A.graph A.palette i d (realTests A.graph i y) hτ,
        ← sum_mul]
      ring
    · rw [factor, if_neg h, zero_mul]
      apply sum_eq_zero
      intro σ hσ
      by_cases hi : A.live i
      · have hz : A.likelihood i y σ = 0 := by
          by_contra hn
          exact h ⟨hi,σ,hσ,hn⟩
        simp [prob,hi,hz]
      · simp [prob,hi]

/-- Conditional mean after a trace, evaluated on a residual assignment. -/
def mean (A : Frame V C) (d : C) : {t : ℕ} → (Fin t → V) → Trace V C t →
    ((V → C) → ℝ) → ((V → C) → ℝ)
  | 0, _, _, F => F
  | _+1, a, y, F => (A.next (a 0) d (y 0)).mean d (Fin.tail a) (Fin.tail y)
      (A.update (a 0) (y 0) F)

theorem branch_mean (a : Fin t → V) (y : Trace V C t) (F g : (V → C) → ℝ) :
    ∑ σ ∈ A.space, A.path d a y σ * (F σ * g (project d a y σ)) =
      A.product d a y * ∑ τ ∈ (A.finish d a y).space, A.mean d a y F τ * g τ := by
  induction t generalizing A F with
  | zero => simp [path,project,product,finish,mean]
  | succ n ih =>
    let B := A.next (a 0) d (y 0)
    let G := fun τ => B.path d (Fin.tail a) (Fin.tail y) τ *
      g (project d (Fin.tail a) (Fin.tail y) τ)
    calc
      _ = ∑ σ ∈ A.space, A.prob (a 0) (y 0) σ *
          (F σ * G (outcome (a 0) d (y 0) σ)) := by
        refine sum_congr rfl fun σ _ => ?_
        rw [path,project]
        unfold G B
        ring
      _ = _ := by
        rw [A.push_mean (a 0) d (y 0) F G, product,finish,mean,mul_assoc,
          ← ih]
        congr 1
        refine sum_congr rfl fun τ _ => ?_
        unfold G B
        ring

theorem joint_mean (j : S ↪ V) (h : Record S V C t) (F g : (V → C) → ℝ) :
    finE A.space (fun σ => A.joint d j h σ * (F σ * g (project d (schedule j h) h.2 σ))) =
      A.ord d j h * (A.childLaw d j h).mean
        (fun τ => A.mean d (schedule j h) h.2 F τ * g τ) := by
  rw [← joint_posterior]
  unfold joint finE
  rw [show (∑ σ ∈ A.space, Endpoint.Order.tupleWeight S t *
      A.path d (schedule j h) h.2 σ * (F σ * g (project d (schedule j h) h.2 σ))) =
      Endpoint.Order.tupleWeight S t *
      (∑ σ ∈ A.space, A.path d (schedule j h) h.2 σ *
        (F σ * g (project d (schedule j h) h.2 σ))) by simp [mul_sum,mul_assoc],
    branch_mean]
  rw [← A.branch d (schedule j h) h.2
    (fun τ => A.mean d (schedule j h) h.2 F τ * g τ)]
  simp only [mul_sum,mul_assoc]

end Endpoint.History.Frame
