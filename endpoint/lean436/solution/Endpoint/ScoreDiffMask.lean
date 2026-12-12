import Endpoint.ScoreDiff
import Endpoint.JointReportParent

/-! # Tree cost of actual mask scores on a marked child -/

namespace Endpoint.JointReport.Draw
open Finset ReportLaw Masks ScoreDiff
open scoped Classical
noncomputable section

variable {V C W X T : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] [Fintype X] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : X → V → Option C) (r : Finset V) (y : Index V C)

def mix (a : V → Option C) (n : ℕ) (w : W × Fin n) : ℝ :=
  D.μ w.1 * (D.U a r w.1 w.2 y / mass s a y)

lemma mix_total (a : V → Option C) (n : ℕ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∑ w, D.mix r y a n w ≤ n := by
  rw [Fintype.sum_prod_type, sum_comm]
  have h : ∀ j : Fin n, (∑ w, D.mix r y a n (w,j)) ≤ 1 := by
    intro j
    exact (D.ratio_avg a r j y).trans_le (ratio_bounds a r hρ hρ' y).2
  exact (sum_le_sum (fun j _ => h j)).trans_eq (by simp)

variable (g ℓ : Index V C → ℝ) (Z : X → W → ℝ) (n : ℕ)

def mult (w : W × Fin n) (i : X) :=
  multiplier (D.U (x i) r w.1) (Z i w.1) w.2

def full (w : W) (i : X) := D.M (x i) w

omit [Fintype X] in
lemma K_mix (a : V → Option C)
    (h : ∀ i w j, D.U (x i) r w j y / mass s (x i) y = D.U a r w j y / mass s a y) :
    (fun i => D.K (x i) r g (Z i) n y) =
      fun i => avg (D.mix r y a n) (fun w =>
        avg (D.full x w.1 i) g * D.mult x r Z n w i) := by
  funext i
  unfold K score avg
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  unfold term
  dsimp only
  rw [← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [mix, full, mult, multiplier, h]
  ring

variable (M : Moves X T)

def charge (a : V → Option C) :=
  avg (D.mix r y a n) (fun w => M.law.mean (Moves.squareMass (D.full x w.1) g))

/-- Cost of (36), with the ratio fixed at a single eligible representative.
Only terms with nonzero mask weight require local estimates. -/
theorem K_cost (a : V → Option C)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (h : ∀ i w j, D.U (x i) r w j y / mass s (x i) y = D.U a r w j y / mass s a y)
    {A B C₀ q : ℝ} (hr : M.Reversible) (hℓ : ∀ z, 0 < ℓ z)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (he : ∀ w, D.mix r y a n w ≠ 0 →
      M.Estimates (D.full x w.1) ℓ (D.mult x r Z n w) q C₀ A B) :
    M.cost (fun i => D.K (x i) r g (Z i) n y) ≤
      n * (((4 * A + 2 * B * q ^ 2) * C₀ * q) * D.charge x r y g n M a) := by
  have hp (w : W × Fin n) : 0 ≤ D.mix r y a n w := by
    obtain ⟨lo,hi⟩ := Thinning.restricted_bounds s ρ a r hρ hρ'.le y
    exact mul_nonneg (D.nonneg _) (div_nonneg (D.U_nonneg a r hρ hρ' _ _ _) (lo.trans hi))
  rw [D.K_mix x r y g Z n a h]
  refine (M.cost_avg _ hp _).trans ?_
  apply mul_le_mul (D.mix_total r y a n hρ hρ') _ _ (Nat.cast_nonneg _)
  · unfold charge avg
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    rw [mul_left_comm _ (D.mix r y a n w)]
    by_cases hw : D.mix r y a n w = 0
    · simp [hw]
    exact mul_le_mul_of_nonneg_left
      (M.term_cost _ g ℓ _ hr hℓ hA hB hC (he w hw)) (hp w)
  · apply sum_nonneg
    intro w _
    exact mul_nonneg (hp w) (sum_nonneg fun i _ => mul_nonneg (M.law.nonneg i)
      (sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (M.nonneg i t)))

/-- The sharp correction is supported only on the base report. -/
def delta (p : X → Index V C → ℝ) (regular : X → Bool) (i : X) :=
  if regular i then correction (p i) (D.K (x i) r g (Z i) n) g base y else 0

theorem H_cost_tree (a : V → Option C)
    (p : X → Index V C → ℝ) (regular : X → Bool)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (h : ∀ i w j, D.U (x i) r w j y / mass s (x i) y = D.U a r w j y / mass s a y)
    {A B C₀ q : ℝ} (hr : M.Reversible) (hℓ : ∀ z, 0 < ℓ z)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (he : ∀ w, D.mix r y a n w ≠ 0 →
      M.Estimates (D.full x w.1) ℓ (D.mult x r Z n w) q C₀ A B)
    (hk : ∀ i t, t ∈ M.trees i → M.k i t = 0 ∨ 1 ≤ M.k i t)
    (hcount : ∀ i, ∑ t ∈ M.trees i, M.k i t ≤ q ^ 2) :
    M.cost (fun i => D.H (x i) r g (Z i) n (p i) (regular i) y) ≤
      2 * (n * (((4 * A + 2 * B * q ^ 2) * C₀ * q) * D.charge x r y g n M a) +
        4 * q ^ 2 * M.law.second (D.delta x r y g Z n p regular)) := by
  have h₁ := D.K_cost x r y g ℓ Z n M a hρ hρ' h hr hℓ hA hB hC he
  have h₂ := M.correction_cost hr hk hcount (D.delta x r y g Z n p regular)
  exact (M.cost_add (fun i => D.K (x i) r g (Z i) n y)
    (D.delta x r y g Z n p regular)).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))

end
end Endpoint.JointReport.Draw

namespace Endpoint.Insertion.Forest
open Finset ScoreDiff

variable {P C X V T : Type*} [Fintype P] [Fintype X] {t : ℕ}
  (G : Forest C X V T t) (A : Pairing P C X t)

/-- The Moves law for an original marked child. -/
noncomputable def moves (p : P) : Moves X T where
  law := A.law (A.last p)
  trees := G.trees (A.last p)
  flip := G.flip (A.last p)
  k := G.k (A.last p) (Fin.last t)
  nonneg := G.k_nonneg _ _

lemma L_bound (H : P → X → ℝ) (b : P → ℝ)
    (h : ∀ p, (G.moves A p).cost (H p) ≤ b p) :
    G.L A H ≤ ∑ p, A.mass p * b p := by
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (A.mass_nonneg p)
  have hp : A.placed H (Fin.last t) (A.last p) = H p := A.placed_put _ _ _
  unfold cost
  rw [hp]
  exact h p

end Endpoint.Insertion.Forest
