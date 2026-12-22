import Mathlib

/-!
# Positive heights from a weak spectral bound

B is the nonnegative input operator. A is an entrywise shrink of B.
The matrix norms below are the maximum absolute row-sum norms.
-/

open scoped Matrix.Norms.Operator
open Finset Filter Topology
noncomputable section
namespace Rising.Resolvent

variable {I : Type*} [Fintype I] [DecidableEq I]

def complexify (A : Matrix I I ℝ) : Matrix I I ℂ := Matrix.of fun i j => (A i j : ℂ)

theorem complex_power (B : Matrix I I ℝ) (n : ℕ) (i j : I) :
    (complexify B ^ n) i j = ((B ^ n) i j : ℂ) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,ih]
    rfl

theorem entry_le (B : Matrix I I ℂ) (i j : I) : ‖B i j‖ ≤ ‖B‖ := by
  have hh : ‖B i j‖₊ ≤ ‖B‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (single_le_sum (s := univ) (f := fun k => ‖B i k‖₊)
      (fun _ _ => bot_le) (mem_univ j)).trans (le_sup (f := fun i => ∑ k, ‖B i k‖₊) (mem_univ i))
  exact hh

variable {A B : Matrix I I ℝ} {c : ℝ}

theorem growth (B : Matrix I I ℂ) (hB : spectralRadius ℂ B ≤ 1)
    {u : ℝ} (hu : 1 < u) : ∀ᶠ n : ℕ in atTop, ‖B ^ n‖ ≤ u^n := by
  have hu₀ : 0 < u := by linarith
  have hh : spectralRadius ℂ B < ENNReal.ofReal u := hB.trans_lt (by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff hu₀]
    exact hu)
  have ht := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B).eventually
    (gt_mem_nhds hh)
  filter_upwards [ht,eventually_gt_atTop 0] with n h hn
  have hf : ‖B ^ n‖ ^ (1/(n:ℝ)) < u := (ENNReal.ofReal_lt_ofReal_iff hu₀).mp h
  rw [one_div] at hf
  have hg := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hf.le n
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne'] at hg

theorem dominated (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : 0 ≤ c) (hab : ∀ i j, A i j ≤ c*B i j) (n : ℕ) (i j : I) :
    0 ≤ (A ^ n) i j ∧ (A ^ n) i j ≤ c^n * (B ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply,one_mul]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    refine ⟨sum_nonneg fun k _ => mul_nonneg (ih i k).1 (ha k j),sum_le_sum fun k _ => ?_⟩
    have h₁ := mul_le_mul (hab k j) (ih i k).2 (ih i k).1 (mul_nonneg hc (hb k j))
    linarith only [h₁]

theorem summable_entries (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : 0 < c) (hc1 : c < 1) (hab : ∀ i j, A i j ≤ c*B i j)
    (hρ : spectralRadius ℂ (complexify B) ≤ 1) (i j : I) :
    Summable fun n : ℕ => (A ^ n) i j := by
  obtain ⟨u,hu,hc'⟩ := exists_between (one_lt_inv₀ hc |>.mpr hc1)
  have hu₀ : 0 < u := by linarith
  have ht : c*u < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp (by simpa using hc')
  apply Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (mul_pos hc hu₀).le ht)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [growth _ hρ hu] with n hn
  obtain ⟨h₀,h₁⟩ := dominated ha hb hc.le hab n i j
  have he := entry_le (complexify B ^ n) i j
  rw [complex_power,Complex.norm_real,Real.norm_eq_abs] at he
  rw [Real.norm_eq_abs,abs_of_nonneg h₀,mul_pow]
  exact h₁.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (he.trans hn)) (pow_nonneg hc.le n))

/-- The weak inequality on the input spectral radius is sufficient, even
if the input operator is reducible. -/
theorem heights (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (hc : 0 < c) (hc1 : c < 1) (hab : ∀ i j, A i j ≤ c*B i j)
    (hρ : spectralRadius ℂ (complexify B) ≤ 1) :
    ∃ x : I → ℝ, (∀ i, 1 ≤ x i) ∧ ∀ i, x i = 1 + ∑ j, A i j * x j := by
  let r (i : I) (n : ℕ) := ∑ j, (A ^ n) i j
  have hsum (i : I) : Summable (r i) := by
    unfold r
    exact summable_sum fun j _ => summable_entries ha hb hc hc1 hab hρ i j
  have h₀ (i : I) : r i 0 = 1 := by simp [r,Matrix.one_apply]
  have hs (i : I) (n : ℕ) : r i (n+1) = ∑ j, A i j * r j n := by
    simp only [r,pow_succ',Matrix.mul_apply,mul_sum]
    rw [sum_comm]
  let x := fun i => ∑' n, r i n
  refine ⟨x,?_,?_⟩
  · intro i
    unfold x
    rw [(hsum i).tsum_eq_zero_add,h₀]
    exact le_add_of_nonneg_right <| tsum_nonneg fun n =>
      sum_nonneg fun j _ => (dominated ha hb hc.le hab (n+1) i j).1
  · intro i
    unfold x
    rw [(hsum i).tsum_eq_zero_add,h₀]
    apply congrArg (1 + ·)
    simp_rw [hs]
    rw [Summable.tsum_finsetSum (f := fun j n => A i j * r j n)
      (fun j _ => (hsum j).mul_left _)]
    exact sum_congr rfl fun j _ => (hsum j).tsum_mul_left _

end Rising.Resolvent
end
