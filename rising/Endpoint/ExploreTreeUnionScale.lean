import ColoringFiveQuarters.Defs

/-! # Logarithmic truncation for a finite family of tests

One extra power of n + 1 absorbs the sum of the two error terms. The
coefficient of the logarithm is uniform in both the graph and the law.
-/

namespace Endpoint.Explore

open Finset Real
open scoped Classical

/-- The finite union bound only needs nonnegative point weights on Ω. -/
theorem mass_any_le_card {X I : Type*} [Fintype I] (Ω : Finset X) (μ : X → ℝ)
    (G : X → Prop) (H : I → X → Prop) (E : ℝ)
    [DecidablePred G] [∀ i, DecidablePred (H i)]
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    (hcover : ∀ x ∈ Ω, G x → ∃ i, H i x)
    (hcase : ∀ i, ∑ x ∈ Ω with H i x, μ x ≤ E) :
    ∑ x ∈ Ω with G x, μ x ≤ Fintype.card I * E := by
  calc
    _ ≤ ∑ x ∈ Ω, ∑ i, if H i x then μ x else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun x hx => ?_
      have hp (i : I) (_ : i ∈ univ) : 0 ≤ if H i x then μ x else 0 :=
        ite_nonneg (hμ x hx) le_rfl
      split
      · rename_i hg
        obtain ⟨i,hi⟩ := hcover x hx hg
        simpa only [if_pos hi] using single_le_sum hp (mem_univ i)
      · exact sum_nonneg hp
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [sum_filter, sum_const, card_univ, nsmul_eq_mul] using sum_le_sum
        (s := univ) (fun i _ => hcase i)

/-- A sufficient coefficient for the desired power, including a fixed
multiplicative prefactor on the dyadic tail. -/
noncomputable def cutoffCoeff (t : ℕ) (C : ℝ) : ℝ :=
  ((t + ⌈C⌉₊ : ℕ) : ℝ) / log 2

theorem cutoffCoeff_pos (t : ℕ) (C : ℝ) (ht : 0 < t) : 0 < cutoffCoeff t C :=
  div_pos (by positivity) (log_pos (by norm_num))

theorem dyadic_error (n t L : ℕ) (C : ℝ) (hn : 0 < n)
    (hL : cutoffCoeff t C * log (n + 1 : ℝ) ≤ L) :
    C / 2^L ≤ 1 / (n + 1 : ℝ)^t := by
  let m := ⌈C⌉₊
  let N := (n + 1 : ℝ)
  have hN : 2 ≤ N := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold N
    linarith
  have hp : 0 < N := by linarith
  have hC : C ≤ N^m := by
    refine (Nat.le_ceil C).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num) hN m))
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hlog : ((t + m : ℕ) : ℝ) * log N ≤ L * log 2 := by
    rw [← div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), ← div_mul_eq_mul_div]
    exact hL
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ N^m * N^t := mul_le_mul_of_nonneg_right hC (pow_nonneg hp.le _)
    _ = N^(t+m) := by rw [pow_add, mul_comm]
    _ ≤ (2:ℝ)^L := by
      have h := exp_le_exp.mpr hlog
      rwa [exp_nat_mul, exp_nat_mul, exp_log hp, exp_log (by norm_num : (0:ℝ) < 2)] at h

/-- Convert one dyadic error and one inverse-power error into the
uniform allowance for a single test. -/
theorem case_error (n t T L : ℕ) (C : ℝ) (hn : 0 < n) (hT : t ≤ T)
    (hL : cutoffCoeff t C * log (n + 1 : ℝ) ≤ L) :
    C / 2^L + 1 / (n + 1 : ℝ)^T ≤ 2 / (n + 1 : ℝ)^t := by
  have h := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by simp : 1 ≤ (n + 1 : ℝ)) hT)
  refine (add_le_add (dyadic_error n t L C hn hL) h).trans ?_
  rw [← add_div]
  norm_num

/-- The union over at most (n + 1)^d cases loses at most d + 1 powers. -/
theorem total_error (n d r m : ℕ) (hn : 0 < n) (hm : m ≤ (n+1)^d) :
    (m : ℝ) * (2 / (n+1 : ℝ)^(d+1+r)) ≤ 1 / (n+1 : ℝ)^r := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ (n+1 : ℝ)^d := by exact_mod_cast hm
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    pow_add, pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hm' (by linarith) (by norm_num) (by positivity)) (by positivity)

end Endpoint.Explore
