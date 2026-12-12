import SpareOne.ConcentrationMoment

/-!
# Simultaneous accuracy of edge estimates

The sample space is a finite product of row-specific supports. Each row
uses N independent trials. The proof expands the variance of a centered
sum and controls the sum of all squared empirical errors at once.
-/

open Finset

namespace SpareOne

variable {α : Type*} {m N : ℕ}

/-- One independent batch of size N for each of m rows. -/
def trials (A : Fin m → Finset α) (N : ℕ) : Finset (Fin m × Fin N → α) :=
  Fintype.piFinset (fun j : Fin m × Fin N => A j.1)

/-- Product law for independent draws from the row distributions. -/
noncomputable def weight (p : Fin m → α → ℝ) (ω : Fin m × Fin N → α) : ℝ :=
  ∏ j, p j.1 (ω j)

/-- Empirical mean for each row. -/
noncomputable def empirical (X : Fin m → α → ℝ) (ω : Fin m × Fin N → α)
    (i : Fin m) : ℝ :=
  (∑ j : Fin N, X i (ω (i,j))) / (N : ℝ)

theorem weight_sum (A : Fin m → Finset α) (p : Fin m → α → ℝ) (N : ℕ)
    (hn : ∀ i, ∑ x ∈ A i, p i x = 1) :
    (∑ ω ∈ trials A N, weight p ω) = 1 := by
  unfold trials weight
  rw [← prod_univ_sum (fun j : Fin m × Fin N => A j.1) (fun j x => p j.1 x)]
  simp [hn]

theorem weight_nonneg {A : Fin m → Finset α} {p : Fin m → α → ℝ}
    (hp : ∀ i, ∀ x ∈ A i, 0 ≤ p i x) {ω : Fin m × Fin N → α} (hω : ω ∈ trials A N) :
    0 ≤ weight p ω :=
  prod_nonneg fun j _ => hp j.1 (ω j) (Fintype.mem_piFinset.mp hω j)

private theorem row_variance (A : Fin m → Finset α) (p X : Fin m → α → ℝ)
    (hN : 0 < (N : ℝ)) (hp : ∀ i, ∀ x ∈ A i, 0 ≤ p i x)
    (hn : ∀ i, ∑ x ∈ A i, p i x = 1)
    (hx : ∀ i, ∀ x ∈ A i, X i x ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) :
    (∑ ω ∈ trials A N, weight p ω *
      (empirical X ω i - (∑ x ∈ A i, p i x * X i x))^2) ≤ 1 / N := by
  let b := ∑ x ∈ A i, p i x * X i x
  let F := fun x => X i x - b
  have hF : ∑ x ∈ A i, p i x * F x = 0 := by
    simp only [F, mul_sub, sum_sub_distrib, ← sum_mul, hn, one_mul, b, sub_self]
  have hb : 0 ≤ b :=
    sum_nonneg fun x h => mul_nonneg (hp i x h) (hx i x h).1
  have hb' : b ≤ 1 := by
    calc
      b ≤ ∑ x ∈ A i, p i x := sum_le_sum fun x h =>
        mul_le_of_le_one_right (hp i x h) (hx i x h).2
      _ = 1 := hn i
  have hVar : ∑ x ∈ A i, p i x * F x ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ x ∈ A i, p i x := by
        apply sum_le_sum
        intro x h
        apply mul_le_of_le_one_right (hp i x h)
        change (X i x - b)^2 ≤ 1
        nlinarith [(hx i x h).1, (hx i x h).2]
      _ = 1 := hn i
  let D := fun k : Fin m × Fin N => A k.1
  let P := fun k : Fin m × Fin N => p k.1
  have hn' : ∀ k, ∑ x ∈ D k, P k x = 1 := fun k => hn k.1
  have hDiag (j : Fin N) : ∑ ω ∈ trials A N, weight p ω * (F (ω (i,j)) * F (ω (i,j))) ≤ 1 := by
    simpa only [trials, weight, D, P, sq] using
      le_trans (expect_one D P hn' (i,j) (fun x => F x ^ 2)).le hVar
  have hOff (j k : Fin N) (h : k ≠ j) :
      ∑ ω ∈ trials A N, weight p ω * (F (ω (i,j)) * F (ω (i,k))) = 0 :=
    (expect_two D P hn' (i,j) (i,k) (by simp [Ne.symm h]) F F).trans (by
      change (∑ x ∈ A i, p i x * F x) * _ = 0
      rw [hF, zero_mul])
  have hsum : (∑ ω ∈ trials A N, weight p ω * (∑ j : Fin N, F (ω (i,j)))^2) ≤ N := by
    calc
      _ = ∑ j : Fin N, ∑ k : Fin N, ∑ ω ∈ trials A N,
          weight p ω * (F (ω (i,j)) * F (ω (i,k))) := by
        simp only [sq, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun ω _ => by rw [mul_comm (F (ω (i,k)))]
      _ ≤ ∑ _j : Fin N, (1 : ℝ) := by
        apply sum_le_sum
        intro j _
        rw [sum_eq_single j (fun k _ h => hOff j k h) (by simp)]
        exact hDiag j
      _ = N := by simp
  have he (ω : Fin m × Fin N → α) :
      empirical X ω i - b = (∑ j : Fin N, F (ω (i,j))) / N := by
    simp only [empirical, F, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div]
    rw [mul_div_cancel_left₀ _ hN.ne']
  change (∑ ω ∈ trials A N, weight p ω * (empirical X ω i - b)^2) ≤ _
  simp_rw [he, div_pow, ← mul_div_assoc]
  rw [← sum_div]
  calc
    _ ≤ (N : ℝ) / (N : ℝ)^2 := div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = 1 / N := by field_simp

private theorem sample_budget {ε : ℝ} (hm : 0 < m) (he : 0 < ε)
    (hN : 4096 * (m : ℝ)^3 / ε^2 ≤ N) :
    0 < (N : ℝ) ∧ m * (1 / (N : ℝ)) ≤ (ε / (32 * m))^2 / 4 := by
  have hn : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨hn, ?_⟩
  have h := (div_le_iff₀ (sq_pos_of_pos he)).mp hN
  field_simp
  nlinarith

/-- Simultaneous accuracy of all the rows implies the event E. Its
probability is at least three quarters at the indicated sample budget. -/
theorem concentration_of {ε : ℝ} (A : Fin m → Finset α) (p X : Fin m → α → ℝ)
    (hm : 0 < m) (he : 0 < ε) (hN : 4096 * (m : ℝ)^3 / ε^2 ≤ N)
    (hp : ∀ i, ∀ x ∈ A i, 0 ≤ p i x) (hn : ∀ i, ∑ x ∈ A i, p i x = 1)
    (hx : ∀ i, ∀ x ∈ A i, X i x ∈ Set.Icc (0 : ℝ) 1)
    (E : (Fin m × Fin N → α) → Prop) [DecidablePred E]
    (hE : ∀ ω ∈ trials A N, (∀ i, |empirical X ω i - (∑ x ∈ A i, p i x * X i x)| ≤
      ε / (32 * m)) → E ω) :
    3/4 ≤ ∑ ω ∈ trials A N, if E ω then weight p ω else 0 := by
  obtain ⟨hn', hbudget⟩ := sample_budget hm he hN
  let d (ω : Fin m × Fin N → α) (i : Fin m) :=
    empirical X ω i - (∑ x ∈ A i, p i x * X i x)
  let t := ε / (32 * m)
  have ht : 0 < t := by unfold t; positivity
  have hpoint (ω) (hω : ω ∈ trials A N) :
      (weight p ω - (if E ω then weight p ω else 0)) * t^2 ≤
        ∑ i, weight p ω * (d ω i)^2 := by
    have hw := weight_nonneg hp hω
    by_cases h : E ω
    · rw [if_pos h, sub_self, zero_mul]
      exact sum_nonneg fun i _ => mul_nonneg hw (sq_nonneg _)
    · rw [if_neg h, sub_zero]
      have hbad : ¬ ∀ i, |d ω i| ≤ t := fun he' => h (hE ω hω he')
      obtain ⟨i, hi⟩ := not_forall.mp hbad
      have hsq : t^2 ≤ (d ω i)^2 := by
        rw [← sq_abs (d ω i)]
        exact pow_le_pow_left₀ ht.le (le_of_not_ge hi) _
      exact (mul_le_mul_of_nonneg_left hsq hw).trans (single_le_sum
        (f := fun i => weight p ω * (d ω i)^2)
        (fun _ _ => mul_nonneg hw (sq_nonneg _)) (mem_univ i))
  have htotal :
      (1 - ∑ ω ∈ trials A N, if E ω then weight p ω else 0) * t^2 ≤ t^2 / 4 := by
    calc
      _ = ∑ ω ∈ trials A N, (weight p ω - (if E ω then weight p ω else 0)) * t^2 := by
         rw [← sum_mul, sum_sub_distrib, weight_sum A p N hn]
      _ ≤ ∑ ω ∈ trials A N, ∑ i, weight p ω * (d ω i)^2 := sum_le_sum hpoint
      _ = ∑ i, ∑ ω ∈ trials A N, weight p ω * (d ω i)^2 := sum_comm
      _ ≤ ∑ _i : Fin m, 1 / (N : ℝ) := sum_le_sum fun i _ =>
        row_variance A p X hn' hp hn hx i
      _ = m * (1 / (N : ℝ)) := by simp
      _ ≤ t^2 / 4 := hbudget
  rw [show t^2 / 4 = 1 / 4 * t^2 by ring] at htotal
  linarith only [le_of_mul_le_mul_right htotal (sq_pos_of_pos ht)]

open scoped Classical in
/-- All empirical means simultaneously lie within the requested tolerance. -/
theorem concentration {ε : ℝ} (A : Fin m → Finset α) (p X : Fin m → α → ℝ)
    (hm : 0 < m) (he : 0 < ε) (hN : 4096 * (m : ℝ)^3 / ε^2 ≤ N)
    (hp : ∀ i, ∀ x ∈ A i, 0 ≤ p i x) (hn : ∀ i, ∑ x ∈ A i, p i x = 1)
    (hx : ∀ i, ∀ x ∈ A i, X i x ∈ Set.Icc (0 : ℝ) 1) :
    3/4 ≤ ∑ ω ∈ trials A N, if (∀ i, |empirical X ω i - (∑ x ∈ A i, p i x * X i x)| ≤
      ε / (32 * m)) then weight p ω else 0 :=
  concentration_of A p X hm he hN hp hn hx _ fun _ _ h => h

end SpareOne
