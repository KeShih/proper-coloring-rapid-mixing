import Endpoint.ErrScoreScalarEdge
import Endpoint.ErrScoreScalarLost

/-! # Summing the scalar variance estimate over oriented inversions -/

open Finset
namespace Endpoint.Masks.Parent
noncomputable section
open scoped Classical

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
  (P : Parent X Y) (r : X → Y → ℝ)

def activeLost (x y : X) := if P.regular x then P.lostCost r x y else 0

lemma activeLost_nonneg (x y : X) : 0 ≤ P.activeLost r x y :=
  ite_nonneg (P.lostCost_nonneg r x y) le_rfl

variable (E : Finset (X × X)) (k : X → X → ℝ)

private theorem incidence [DecidableEq X] (g : X → X → ℝ) (v : X → ℝ)
    {D : ℝ} (hv : ∀ x, 0 ≤ v x)
    (hc : ∀ x, ∑ e ∈ E, (if e.1 = x then g e.1 e.2 else 0) ≤ D) :
    ∑ e ∈ E, g e.1 e.2 * v e.1 ≤ D * ∑ x, v x := by
  calc
    _ = ∑ x, (∑ e ∈ E, if e.1 = x then g e.1 e.2 else 0) * v x := by
      simp only [sum_mul,ite_mul,zero_mul]
      rw [sum_comm (s := univ)]
      exact sum_congr rfl fun e _ => by simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hc x) (hv x)

theorem lost_sum [DecidableEq X] {q : ℝ}
    (hc : ∀ x z, ∑ e ∈ E, (if e.1 = x then
      (if r e.2 z < r e.1 z then (1:ℝ) else 0) else 0) ≤ 3*q) :
    ∑ e ∈ E, P.activeLost r e.1 e.2 ≤ (3*q) * ∑ x, P.dispersion x := by
  let v (z : Y) (x : X) :=
    if P.regular x then P.p x z * P.t x z * (P.e z - P.meanRestricted x)^2 else 0
  let g (z : Y) (x y : X) := if r y z < r x z then (1:ℝ) else 0
  have hv (z x) : 0 ≤ v z x := ite_nonneg
    (mul_nonneg (mul_nonneg (P.p_nonneg x z) (P.t_nonneg x z)) (sq_nonneg _)) le_rfl
  have hd x : P.dispersion x = ∑ z, v z x := by
    by_cases h : P.regular x <;> simp [dispersion,v,h,avg,mul_assoc]
  have he (x y) : P.activeLost r x y = ∑ z, g z x y * v z x := by
    by_cases h : P.regular x
    · simp only [activeLost,h,if_true,lostCost,v,g]
      exact sum_congr rfl fun z _ => by split <;> simp
    · simp [activeLost,h,v]
  simp_rw [he,hd]
  rw [sum_comm,sum_comm (s := univ) (t := univ (α := Y)),mul_sum]
  exact sum_le_sum fun z _ => incidence E (g z) (v z) (hv z) fun x => hc x z

omit [Fintype X] in
private theorem reverse_sum (hs : ∀ e ∈ E, Prod.swap e ∈ E) (v : X → X → ℝ) :
    (∑ e ∈ E, v e.2 e.1) = ∑ e ∈ E, v e.1 e.2 := by
  exact sum_bij' (fun e _ => Prod.swap e) (fun e _ => Prod.swap e)
    hs hs (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable {P} {L : P.Lift S} (b : Cutoff L) (χ : X → ℝ)

def Cutoff.edgeExpense (r : X → Y → ℝ) (D M : ℝ) (x y : X) : ℝ :=
  D * (k x y * b.row x) + M * P.activeLost r x y

theorem Cutoff.expense_sum [DecidableEq X] {D M q : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hk : ∀ x, ∑ e ∈ E, (if e.1 = x then k e.1 e.2 else 0) ≤ q^2)
    (hc : ∀ x z, ∑ e ∈ E, (if e.1 = x then
      (if r e.2 z < r e.1 z then (1:ℝ) else 0) else 0) ≤ 3*q) :
    ∑ e ∈ E, b.edgeExpense k r D M e.1 e.2 ≤
      D * (q^2 * ∑ x, b.row x) + M * (3*q * ∑ x, P.dispersion x) := by
  unfold edgeExpense
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (incidence E k b.row b.row_nonneg hk) hD)
    (mul_le_mul_of_nonneg_left (P.lost_sum r E hc) hM)

theorem Cutoff.variance_sum [DecidableEq X] {D M q : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hμ : ∀ x, P.μ x = 1 / Fintype.card X)
    (hs : ∀ e ∈ E, Prod.swap e ∈ E)
    (hk : ∀ x, ∑ e ∈ E, (if e.1 = x then k e.1 e.2 else 0) ≤ q^2)
    (hc : ∀ x z, ∑ e ∈ E, (if e.1 = x then
      (if r e.2 z < r e.1 z then (1:ℝ) else 0) else 0) ≤ 3*q)
    (hedge : ∀ e ∈ E,
      (P.clipped χ e.1 - P.clipped χ e.2)^2 / k e.1 e.2 ≤
        b.edgeExpense k r D M e.1 e.2 + b.edgeExpense k r D M e.2 e.1)
    (htree : P.centeredVar χ ≤
      (∑ e ∈ E, (P.clipped χ e.1 - P.clipped χ e.2)^2 / k e.1 e.2) /
        (2 * Fintype.card X)) :
    P.centeredVar χ ≤ D*q^2 * b.U + M*(3*q)*avg P.μ P.dispersion := by
  have he := sum_le_sum hedge
  rw [sum_add_distrib,reverse_sum E hs (b.edgeExpense k r D M),← two_mul] at he
  have hub := he.trans (mul_le_mul_of_nonneg_left (b.expense_sum r E k hD hM hk hc) (by norm_num))
  refine htree.trans ((div_le_div_of_nonneg_right hub (by positivity)).trans_eq ?_)
  change _ = D*q^2 * avg P.μ b.row + _
  unfold avg
  simp_rw [hμ]
  rw [← mul_sum,← mul_sum,div_eq_mul_inv,mul_inv]
  ring

end
end Endpoint.Masks.Parent
