import Potts.Sampling.Lazy

/-! # Runs of a deterministic update on a tape of uniform tickets

`run step x t w` applies the update `step` to the successive tickets of the
tape `w : Fin t → T`. Under the uniform law on tapes, the endpoint has the
law of the `t`-th power of the one-ticket kernel `lawOf step`
(as `SpareOne.runTape_law`, for an arbitrary finite ticket type).
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

variable {α T : Type*}

/-- Apply the successive tickets of a tape. -/
def run (step : α → T → α) (x : α) : (t : ℕ) → (Fin t → T) → α
  | 0, _ => x
  | t + 1, w => run step (step x (w 0)) t (Fin.tail w)

/-- The law of one update under a uniform ticket. -/
noncomputable def lawOf [Fintype T] [DecidableEq α] (step : α → T → α) (x y : α) : ℝ :=
  (∑ ω : T, if step x ω = y then (1 : ℝ) else 0) / Fintype.card T

theorem run_mem {step : α → T → α} {A : Finset α} (hstep : ∀ x ∈ A, ∀ ω, step x ω ∈ A)
    {x : α} (hx : x ∈ A) (t : ℕ) (w : Fin t → T) : run step x t w ∈ A := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih (hstep _ hx (w 0)) (Fin.tail w)

variable [Fintype T] [DecidableEq α]

theorem lawOf_stoch [Nonempty T] {step : α → T → α} {A : Finset α}
    (hstep : ∀ x ∈ A, ∀ ω, step x ω ∈ A) : Stoch A (lawOf step) := by
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  intro x hx
  refine ⟨fun y _ => div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) hT.le, ?_⟩
  unfold lawOf
  rw [← sum_div, sum_comm]
  have e : ∀ ω : T, (∑ y ∈ A, if step x ω = y then (1 : ℝ) else 0) = 1 := fun ω => by
    rw [sum_ite_eq, if_pos (hstep x hx ω)]
  rw [sum_congr rfl fun ω _ => e ω, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self hT.ne'

/-- Integrating a test function over one ticket is matrix application. -/
private theorem ticket_sum [Nonempty T] {step : α → T → α} {A : Finset α}
    (hstep : ∀ x ∈ A, ∀ ω, step x ω ∈ A) {x : α} (hx : x ∈ A) (f : α → ℝ) :
    ∑ ω, f (step x ω) = (Fintype.card T : ℝ) * ∑ y ∈ A, lawOf step x y * f y := by
  have hn : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [mul_sum]
  have aux (y : α) :
      (Fintype.card T : ℝ) * (lawOf step x y * f y) =
        ∑ ω, if step x ω = y then f y else 0 := by
    unfold lawOf
    rw [← mul_assoc, mul_div_cancel₀ _ hn, sum_mul]
    exact sum_congr rfl fun ω _ => by split <;> simp
  rw [sum_congr rfl fun y _ => aux y, sum_comm]
  exact sum_congr rfl fun ω _ => by rw [sum_ite_eq, if_pos (hstep _ hx _)]

/-- Count the tapes leading to `y`, without normalizing. -/
private theorem tape_sum [Nonempty T] {step : α → T → α} {A : Finset α}
    (hstep : ∀ x ∈ A, ∀ ω, step x ω ∈ A) {x : α} (hx : x ∈ A) (y : α) (t : ℕ) :
    (∑ w : Fin t → T, if run step x t w = y then (1 : ℝ) else 0) =
      (Fintype.card T : ℝ) ^ t * markovPow A (lawOf step) t x y := by
  induction t generalizing x with
  | zero => by_cases h : x = y <;> simp [run, markovPow, h]
  | succ t ih =>
    let e := Fin.consEquiv (n := t) (fun _ => T)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have per_head (ω : T) :
        (∑ w : Fin t → T, if run step x (t + 1) (e (ω, w)) = y then (1 : ℝ) else 0) =
          (Fintype.card T : ℝ) ^ t * markovPow A (lawOf step) t (step x ω) y := by
      have hw (w : Fin t → T) :
          run step x (t + 1) (e (ω, w)) = run step (step x ω) t w := by
        change run step (step x (Fin.cons (α := fun _ : Fin (t + 1) => T) ω w 0))
          t (Fin.tail (Fin.cons (α := fun _ : Fin (t + 1) => T) ω w)) = _
        rw [Fin.cons_zero, Fin.tail_cons]
      simp_rw [hw]
      exact ih (hstep _ hx ω)
    rw [sum_congr rfl (fun ω _ => per_head ω), ← mul_sum,
      ticket_sum hstep hx (fun z => markovPow A (lawOf step) t z y),
      pow_succ, mul_assoc, markovPow]

/-- The uniform law on tapes pushes forward to the `t`-step law. -/
theorem run_law [Nonempty T] {step : α → T → α} {A : Finset α}
    (hstep : ∀ x ∈ A, ∀ ω, step x ω ∈ A) {x : α} (hx : x ∈ A) (y : α) (t : ℕ) :
    ((univ.filter fun w : Fin t → T => run step x t w = y).card : ℝ) /
      (Fintype.card T : ℝ) ^ t = markovPow A (lawOf step) t x y := by
  have hs := tape_sum hstep hx y t
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
  have hT : (Fintype.card T : ℝ) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_pos.ne')
  rw [hs, mul_div_cancel_left₀ _ hT]

end Potts.Sampling
