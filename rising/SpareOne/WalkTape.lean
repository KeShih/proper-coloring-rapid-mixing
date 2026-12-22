import SpareOne.WalkStep

/-!
# A finite uniform random tape for a prescribed number of kernel steps

The tape recurrence is deterministic. Each entry selects a complete lazy update,
and decomposing a tape into head and tail gives exactly the Markov power formula.
-/

open Finset ColoringFiveQuarters

namespace SpareOne

section Generic

variable {α : Type*} {D : ℕ}

/-- Given an update indexed by one of D equiprobable tickets, apply the
successive tickets from a fixed tape. This recursion uses no randomness. -/
def runTape (step : α → Fin D → α) (x : α) : (t : ℕ) → (Fin t → Fin D) → α
  | 0, _ => x
  | t + 1, w => runTape step (step x (w 0)) t (Fin.tail w)

theorem runTape_mem {step : α → Fin D → α} {A : Finset α}
    (hstep : ∀ x ∈ A, ∀ i, step x i ∈ A)
    {x : α} (hx : x ∈ A) (t : ℕ) (w : Fin t → Fin D) :
    runTape step x t w ∈ A := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih (hstep _ hx (w 0)) (Fin.tail w)

variable [DecidableEq α] {step : α → Fin D → α} {A : Finset α} {P : α → α → ℝ}

/-- Integrating a test function over the first ticket is matrix application. -/
private theorem ticket_sum (hD : 0 < D)
    (hstep : ∀ x ∈ A, ∀ i, step x i ∈ A)
    (hlaw : ∀ x ∈ A, ∀ y ∈ A,
      (∑ i, if step x i = y then (1 : ℝ) else 0) / (D : ℝ) = P x y)
    {x : α} (hx : x ∈ A) (f : α → ℝ) :
    ∑ i, f (step x i) = (D : ℝ) * ∑ y ∈ A, P x y * f y := by
  have hn : (D : ℝ) ≠ 0 := by positivity
  rw [mul_sum]
  have aux (y : α) (hy : y ∈ A) :
      (D : ℝ) * (P x y * f y) = ∑ i, if step x i = y then f y else 0 := by
    rw [← hlaw x hx y hy, ← mul_assoc, mul_div_cancel₀ _ hn, sum_mul]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [sum_congr rfl aux, sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_eq, if_pos (hstep _ hx _)]

/-- Count the tapes leading to y, without normalizing. -/
private theorem tape_sum (hD : 0 < D)
    (hstep : ∀ x ∈ A, ∀ i, step x i ∈ A)
    (hlaw : ∀ x ∈ A, ∀ y ∈ A,
      (∑ i, if step x i = y then (1 : ℝ) else 0) / (D : ℝ) = P x y)
    {x : α} (hx : x ∈ A) (y : α) (t : ℕ) :
    (∑ w : Fin t → Fin D, if runTape step x t w = y then (1 : ℝ) else 0) =
      (D : ℝ) ^ t * markovPow A P t x y := by
  induction t generalizing x with
  | zero => by_cases h : x = y <;> simp [runTape, markovPow, h]
  | succ t ih =>
    let e := Fin.consEquiv (n := t) (fun _ => Fin D)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have per_head (i : Fin D) :
        (∑ w : Fin t → Fin D, if runTape step x (t+1) (e (i,w)) = y then (1 : ℝ) else 0) =
          (D : ℝ) ^ t * markovPow A P t (step x i) y := by
      have hw (w : Fin t → Fin D) :
          runTape step x (t+1) (e (i,w)) = runTape step (step x i) t w := by
        change runTape step (step x (Fin.cons (α := fun _ : Fin (t+1) => Fin D) i w 0))
          t (Fin.tail (Fin.cons (α := fun _ : Fin (t+1) => Fin D) i w)) = _
        rw [Fin.cons_zero, Fin.tail_cons]
      simp_rw [hw]
      exact ih (hstep _ hx i)
    rw [sum_congr rfl (fun i _ => per_head i), ← mul_sum,
      ticket_sum hD hstep hlaw hx (fun z => markovPow A P t z y),
      pow_succ, mul_assoc, markovPow]

/-- The uniform law on length-t tapes pushes forward to the t-step transition law. -/
theorem runTape_law (hD : 0 < D)
    (hstep : ∀ x ∈ A, ∀ i, step x i ∈ A)
    (hlaw : ∀ x ∈ A, ∀ y ∈ A,
      (∑ i, if step x i = y then (1 : ℝ) else 0) / (D : ℝ) = P x y)
    {x y : α} (hx : x ∈ A) (_hy : y ∈ A) (t : ℕ) :
    (((univ.filter fun w : Fin t → Fin D => runTape step x t w = y).card : ℝ) /
      (Fintype.card (Fin t → Fin D) : ℝ)) = markovPow A P t x y := by
  have hs := tape_sum hD hstep hlaw hx y t
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
  rw [hs, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    mul_div_cancel_left₀ _ (by positivity : (D : ℝ) ^ t ≠ 0)]

end Generic


variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (q : ℕ) (rank : V → ℕ)

/-- Feed one tape entry to each lazy tree walk transition. -/
noncomputable def walkTape (x : V → ℕ) (t : ℕ)
    (w : Fin t → Fin (2 * Fintype.card V * q)) : V → ℕ :=
  runTape (walkStep G L q rank) x t w

theorem walkTape_mem {x : V → ℕ} (hx : x ∈ Ω G L) (t : ℕ)
    (w : Fin t → Fin (2 * Fintype.card V * q)) :
    walkTape G L q rank x t w ∈ Ω G L :=
  runTape_mem (fun _ hx => walkStep_mem G L q rank hx) hx t w

/-- Exact joint law of all the choices in one run, including the zero-step run. -/
theorem walkTape_law [Nonempty V] (hs : ∀ i, L i ⊆ range q) (hq : 0 < q)
    (hr : Function.Injective rank) {x y : V → ℕ} (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (t : ℕ) :
    (((univ.filter fun w : Fin t → Fin (2 * Fintype.card V * q) =>
        walkTape G L q rank x t w = y).card : ℝ) /
      (Fintype.card (Fin t → Fin (2 * Fintype.card V * q)) : ℝ)) =
      markovPow (Ω G L) (kernel G L q) t x y :=
  runTape_law (step := walkStep G L q rank) (by positivity)
    (fun _ h => walkStep_mem G L q rank h)
    (fun _ h₁ _ h₂ => walkStep_law G L q rank hs hq hr h₁ h₂) hx hy t

end SpareOne
