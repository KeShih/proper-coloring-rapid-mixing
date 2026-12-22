import Endpoint.HistoryState

/-! # Fixed schedules and the posterior law on a report branch -/

open Finset ColoringFiveQuarters

noncomputable section

namespace Endpoint.History

abbrev Trace (V C : Type*) (t : ℕ) := Fin t → Event V C

namespace Frame

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (A : Frame V C) (d : C) {t : ℕ} (a : Fin t → V) (y : Trace V C t)

def finish (A : Frame V C) (d : C) : {t : ℕ} → (Fin t → V) → Trace V C t → Frame V C
  | 0, _, _ => A
  | _+1, a, y => (A.next (a 0) d (y 0)).finish d (Fin.tail a) (Fin.tail y)

def project (d : C) : {t : ℕ} → (Fin t → V) → Trace V C t → (V → C) → V → C
  | 0, _, _, σ => σ
  | _+1, a, y, σ => project d (Fin.tail a) (Fin.tail y) (outcome (a 0) d (y 0) σ)

def path (A : Frame V C) (d : C) : {t : ℕ} → (Fin t → V) → Trace V C t → (V → C) → ℝ
  | 0, _, _, _ => 1
  | _+1, a, y, σ => A.prob (a 0) (y 0) σ *
      (A.next (a 0) d (y 0)).path d (Fin.tail a) (Fin.tail y) (outcome (a 0) d (y 0) σ)

def product (A : Frame V C) (d : C) : {t : ℕ} → (Fin t → V) → Trace V C t → ℝ
  | 0, _, _ => 1
  | _+1, a, y => A.factor (a 0) (y 0) *
      (A.next (a 0) d (y 0)).product d (Fin.tail a) (Fin.tail y)

lemma path_nonneg (σ : V → C) : 0 ≤ A.path d a y σ := by
  induction t generalizing A σ with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (A.prob_nonneg _ _ _) (ih _ _ _ _)

theorem path_sum {σ : V → C} (hσ : σ ∈ A.space) :
    ∑ y, A.path d a y σ = 1 := by
  induction t generalizing A σ with
  | zero => simp [path]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Event V C)).sum_comp, Fintype.sum_prod_type,
      ← A.prob_sum (a 0) hσ]
    apply sum_congr rfl
    intro e _
    change (∑ z : Trace V C n, A.path d a (Fin.cons e z) σ) = _
    simp only [path,Fin.cons_zero,Fin.tail_cons,← mul_sum]
    by_cases he : A.prob (a 0) e σ = 0
    · rw [he,zero_mul]
    rw [ih _ _ (A.forward (a 0) d e hσ he),mul_one]

/-- The mass of every final coloring is the same product of raw weights.
No division by intermediate branch probabilities is needed. -/
theorem branch (f : (V → C) → ℝ) :
    ∑ σ ∈ A.space, A.path d a y σ * f (project d a y σ) =
      A.product d a y * ∑ τ ∈ (A.finish d a y).space, f τ := by
  induction t generalizing A with
  | zero => simp [path,project,product,finish]
  | succ n ih =>
    simp only [path,project,product,finish,mul_assoc]
    rw [A.push (a 0) d (y 0) (fun τ =>
      (A.next (a 0) d (y 0)).path d (Fin.tail a) (Fin.tail y) τ *
      f (project d (Fin.tail a) (Fin.tail y) τ)), ih]

def mass := finE A.space (A.path d a y)

lemma mass_nonneg : 0 ≤ A.mass d a y := finE_nonneg _ (fun σ _ => A.path_nonneg d a y σ)

theorem mass_sum (hne : A.space.Nonempty) : ∑ y, A.mass d a y = 1 := by
  unfold mass finE
  rw [← sum_div, sum_comm, sum_congr rfl (fun σ hσ => A.path_sum d a hσ)]
  simp [Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne']

theorem history_mass :
    A.mass d a y = A.product d a y * (A.finish d a y).space.card / A.space.card := by
  unfold mass finE
  congr 1
  simpa using A.branch d a y (fun _ => 1)

theorem posterior (f : (V → C) → ℝ) :
    finE A.space (fun σ => A.path d a y σ * f (project d a y σ)) =
      A.mass d a y * finE (A.finish d a y).space f := by
  rw [history_mass]
  unfold finE
  rw [branch]
  by_cases he : (A.finish d a y).space.card = 0
  · simp [card_eq_zero.mp he]
  have hn : ((A.finish d a y).space.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ hn]

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem exterior (σ : V → C) (v : V) (hv : ∀ j, a j ≠ v) : project d a y σ v = σ v := by
  induction t generalizing σ with
  | zero => rfl
  | succ n ih =>
    rw [project, ih (Fin.tail a) (Fin.tail y) _ (fun j => hv j.succ)]
    cases y 0 <;> simp [outcome,Erasure.project,recolor,(hv 0).symm]

end Frame
end Endpoint.History
