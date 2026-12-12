import Endpoint.Explore
import Endpoint.ExploreTests

/-! # Price bounds for tests of a discovery tree

In a small bin the empty group has unit weight. Every other permitted
group pays for the threshold in its number of users. A second exponential
tilt therefore bounds the sum over every possible group.
-/

namespace Endpoint.Explore

open Finset Real

variable {I J : Type*}

/-- A labeled block meeting the test contributes at least once when we
sum the forced prices over the tested positions. -/
theorem touch_cost [DecidableEq J] (V : Finset I) (tested : Finset J)
    (users : I → Finset J) (α : I → ℝ) (r : ℝ)
    (hα : ∀ i ∈ V, 0 ≤ α i)
    (ht : ∀ i ∈ V, ∃ x ∈ tested, x ∈ users i)
    (hh : ∀ x ∈ tested, ∑ i ∈ V with x ∈ users i, α i ≤ r) :
    ∑ i ∈ V, α i ≤ tested.card * r := by
  calc
    _ ≤ ∑ i ∈ V, ∑ x ∈ tested, if x ∈ users i then α i else 0 := by
      apply sum_le_sum
      intro i hi
      obtain ⟨x,hx,hxi⟩ := ht i hi
      have h (y : J) (_ : y ∈ tested) : 0 ≤ if y ∈ users i then α i else 0 :=
        ite_nonneg (hα i hi) le_rfl
      simpa only [if_pos hxi] using single_le_sum h hx
    _ = ∑ x ∈ tested, ∑ i ∈ V with x ∈ users i, α i := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ _ := by simpa using sum_le_sum hh

/-- The full bin size determines the threshold, even if earlier stages
have already discovered some of the tested blocks. -/
theorem bin_budget (n q ℓ : ℕ) (R Q : ℝ) (hQ : 1 ≤ Q) (hR : R ≤ Q) :
    (n : ℝ) * (R / q) ≤ (⌈Q * (n / (q : ℝ) + ℓ + 1)⌉₊ : ℝ) - (ℓ + 1 : ℝ) := by
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ = R * (n / (q : ℝ)) + (ℓ + 1 : ℝ) := by ring
    _ ≤ Q * (n / (q : ℝ)) + Q * (ℓ + 1 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hR (by positivity))
        (le_mul_of_one_le_left (by positivity) hQ)
    _ = _ := by ring

/-- The large-incidence stage has total exponent at most one whenever
the boundary coefficient times the forced price is below the cutoff. -/
theorem large_budget (n q : ℕ) (R ξ lam : ℝ) (hq : 0 < q)
    (hξ : 0 < ξ) (hR : 0 ≤ R) (hl : lam * R ≤ ξ)
    (hn : (n : ℝ) * (ξ * q) ≤ lam * q * q) :
    (n : ℝ) * (R / q) ≤ 1 := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (q : ℝ)), one_mul]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < ξ * (q : ℝ))
  calc
    _ = (n : ℝ) * (ξ * q) * R := by ring
    _ ≤ lam * q * q * R := mul_le_mul_of_nonneg_right hn hR
    _ = lam * R * (q * (q : ℝ)) := by ring
    _ ≤ ξ * (q * (q : ℝ)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring

/-- The price of all possible child groups in one bin, including
the empty group corresponding to a failed test. -/
theorem bin_cost [DecidableEq I] (V : Finset I) (α : I → ℝ) (k : I → ℕ)
    (s ℓ : ℕ) (hα : ∀ i ∈ V, 0 ≤ α i)
    (hcost : ∑ i ∈ V, α i * exp (k i) ≤ (s : ℝ) - (ℓ + 1 : ℝ)) :
    (∑ D ∈ V.powerset with D = ∅ ∨ s ≤ ∑ i ∈ D, k i, ∏ i ∈ D, α i) ≤
      exp (exp (-(ℓ + 1 : ℝ))) := by
  let T := V.powerset.filter (fun D => D = ∅ ∨ s ≤ ∑ i ∈ D, k i)
  have hT : (∅ : Finset I) ∈ T := by simp [T]
  rw [← sum_erase_add T (fun D => ∏ i ∈ D, α i) hT, prod_empty]
  refine le_trans (add_le_add_left ?_ (1 : ℝ)) (add_one_le_exp _)
  let w (i : I) := α i * exp (k i)
  have hw (i : I) (hi : i ∈ V) : 0 ≤ w i := mul_nonneg (hα i hi) (exp_pos _).le
  have hsub : T.erase ∅ ⊆ V.powerset := (erase_subset _ _).trans (filter_subset _ _)
  calc
    _ ≤ ∑ D ∈ T.erase ∅, exp (-(s : ℝ)) * ∏ i ∈ D, w i := by
      apply sum_le_sum
      intro D hD
      obtain ⟨hne,hm⟩ := mem_erase.mp hD
      have hk := (mem_filter.mp hm).2.resolve_left hne
      have hk' : (s : ℝ) ≤ ∑ i ∈ D, (k i : ℝ) := by exact_mod_cast hk
      simp only [w, prod_mul_distrib, ← exp_sum]
      rw [mul_left_comm, ← exp_add]
      refine le_mul_of_one_le_right (prod_nonneg fun i hi =>
        hα i (mem_powerset.mp (hsub hD) hi)) ?_
      exact one_le_exp_iff.mpr (by linarith)
    _ ≤ exp (-(s : ℝ)) * exp (∑ i ∈ V, w i) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (subsets_exp V w hw)) (exp_pos _).le
      exact sum_le_sum_of_subset_of_nonneg hsub fun D hD _ =>
        prod_nonneg fun i hi => hw i (mem_powerset.mp hD hi)
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      change ∑ i ∈ V, w i ≤ _ at hcost
      linarith

/-- The excess exponents of all bins at one parent sum to at most one. -/
theorem bin_series (T : Finset ℕ) : ∑ ℓ ∈ T, exp (-(ℓ + 1 : ℝ)) ≤ 1 := by
  have he : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  let n := T.sup id + 1
  have hsub : T ⊆ range n := fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) h))
  calc
    _ ≤ ∑ ℓ ∈ T, (1/2:ℝ)^ℓ * (1/2) := by
      refine sum_le_sum fun ℓ _ => ?_
      rw [show -(ℓ + 1 : ℝ) = ℓ * (-1 : ℝ) + -1 by ring, exp_add, exp_nat_mul]
      exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le he _) he (exp_pos _).le (by positivity)
    _ ≤ ∑ ℓ ∈ range n, (1/2:ℝ)^ℓ * (1/2) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← sum_mul]
      have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      norm_num [Nat.Ico_zero_eq_range] at hg
      linarith

end Endpoint.Explore
