import SpareOne.ConcentrationMedian

/-!
# Confidence amplification by independent medians

The moment of three to the power of the failure count factorizes over
independent batches. A wrong median requires at least half the trials to
fail. This estimate converts success probability 3/4 to arbitrary confidence.
-/

open Finset

namespace SpareOne

variable {α : Type*}

/-- A wrong median requires at least r+1 bad draws. -/
private theorem bad_median_moment {r : ℕ} (y : Fin (2*r+1) → ℝ) (z t : ℝ)
    (h : ¬ |median y - z| ≤ t) :
    (3 : ℝ)^(r+1) ≤ ∏ i, if |y i - z| ≤ t then (1 : ℝ) else 3 := by
  rw [prod_ite (fun _ => (1 : ℝ)) (fun _ => 3), prod_const_one, one_mul, prod_const]
  apply pow_le_pow_right₀ (by norm_num)
  have hgood := mt (median_good y z t) h
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => |y i - z| ≤ t)
  rw [card_univ, Fintype.card_fin] at hc
  omega

/-- Repeating 2r+1 times and taking the median makes the failure
probability at most (3/4)^r. -/
theorem median_boost (A : Finset α) (p Y : α → ℝ) (z t : ℝ) (r : ℕ)
    (hp : ∀ a ∈ A, 0 ≤ p a) (hn : ∑ a ∈ A, p a = 1)
    (h : 3/4 ≤ ∑ a ∈ A, if |Y a - z| ≤ t then p a else 0) :
    1 - (3/4 : ℝ)^r ≤ ∑ ω ∈ Fintype.piFinset (fun _ : Fin (2*r+1) => A),
      if |median (fun i => Y (ω i)) - z| ≤ t then ∏ i, p (ω i) else 0 := by
  let S := Fintype.piFinset (fun _ : Fin (2*r+1) => A)
  let P := fun ω : Fin (2*r+1) → α => ∏ i, p (ω i)
  let a := fun x => p x * (if |Y x - z| ≤ t then 1 else 3)
  have ha : ∀ x ∈ A, 0 ≤ a x := by
    intro x hx
    exact mul_nonneg (hp _ hx) (by split <;> norm_num)
  have ha' : ∑ x ∈ A, a x ≤ 3/2 := by
    calc
      _ = ∑ x ∈ A, (3*p x - 2*(if |Y x - z| ≤ t then p x else 0)) := by
         apply sum_congr rfl
         intro x _
         unfold a
         split <;> ring
      _ ≤ 3/2 := by
         rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hn]
         linarith
  have hsum : ∑ ω ∈ S, P ω = 1 := by
    unfold P S
    rw [← prod_univ_sum (fun _ : Fin (2*r+1) => A) (fun _ => p)]
    simp [hn]
  let Q := fun ω : Fin (2*r+1) → α =>
    if |median (fun i => Y (ω i)) - z| ≤ t then P ω else 0
  have hpoint (ω) (hω : ω ∈ S) :
      (P ω - Q ω) * 3^(r+1) ≤ ∏ i, a (ω i) := by
    unfold Q
    split
    · rw [sub_self, zero_mul]
      exact prod_nonneg fun i _ => ha _ (Fintype.mem_piFinset.mp hω i)
    · next hbad =>
      rw [sub_zero]
      unfold a
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (bad_median_moment (fun i => Y (ω i)) z t hbad)
        (prod_nonneg fun i _ => hp _ (Fintype.mem_piFinset.mp hω i))
  have htail : (1 - ∑ ω ∈ S, Q ω) * 3^(r+1) ≤ (3/4 : ℝ)^r * 3^(r+1) := by
    calc
      _ = ∑ ω ∈ S, (P ω - Q ω) * 3^(r+1) := by
        rw [← sum_mul, sum_sub_distrib, hsum]
      _ ≤ ∑ ω ∈ S, ∏ i, a (ω i) := sum_le_sum hpoint
      _ = (∑ x ∈ A, a x)^(2*r+1) := by
        unfold S
        rw [← prod_univ_sum (fun _ : Fin (2*r+1) => A) (fun _ => a)]
        simp
      _ ≤ (3/2 : ℝ)^(2*r+1) :=
        pow_le_pow_left₀ (sum_nonneg ha) ha' _
      _ = (3/4 : ℝ)^r * 3^(r+1) / 2 := by
        rw [pow_succ, pow_mul, pow_succ (3 : ℝ) r, show (3/2 : ℝ)^2 = 3/4 * 3 by norm_num, mul_pow]
        ring
      _ ≤ (3/4 : ℝ)^r * 3^(r+1) := half_le_self (by positivity)
  exact sub_le_comm.mp (le_of_mul_le_mul_right htail (by positivity))

/-- A logarithmic number of independent repetitions suffices. -/
theorem median_confidence (A : Finset α) (p Y : α → ℝ) (z t : ℝ) (r : ℕ)
    (hp : ∀ a ∈ A, 0 ≤ p a) (hn : ∑ a ∈ A, p a = 1)
    (h : 3/4 ≤ ∑ a ∈ A, if |Y a - z| ≤ t then p a else 0)
    {δ : ℝ} (hδ : 0 < δ) (hr : 4 * Real.log (1 / δ) ≤ r) :
    1 - δ ≤ ∑ ω ∈ Fintype.piFinset (fun _ : Fin (2*r+1) => A),
      if |median (fun i => Y (ω i)) - z| ≤ t then ∏ i, p (ω i) else 0 := by
  refine le_trans (sub_le_sub_left ?_ 1) (median_boost A p Y z t r hp hn h)
  calc
    (3/4 : ℝ)^r ≤ (Real.exp (-1/4))^r := by
      apply pow_le_pow_left₀ (by norm_num)
      linarith [Real.add_one_le_exp (-1/4)]
    _ = Real.exp (r * (-1/4)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log δ) := by
      rw [one_div, Real.log_inv] at hr
      exact Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

end SpareOne
