import Mathlib

/-!
# Bounding the number of independent cycle closures

Assume the entropy inequality of a uniform directed-edge walk.
The largest degree and the total excess are then bounded by the
total log discount. The estimates are independent of the alphabet
and of the number of nodes.
-/

open Finset Real
noncomputable section
namespace Rising.Discount

variable {X : Type*} [Fintype X]

def cost (d : ℕ) : ℝ := d*Real.log ((d:ℝ)-1)

theorem local_cost {n : ℕ} (hn : 2 ≤ n) :
    ((n:ℝ)-2)*Real.log 2 ≤ cost n := by
  by_cases h : 2 = n
  · subst n
    norm_num [cost]
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ (n:ℝ)-1 by linarith)
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n),hp]

theorem cost_nn {n : ℕ} (hn : 2 ≤ n) : 0 ≤ cost n := by
  have h : 0 ≤ (n:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast hn)
  exact (mul_nonneg h (Real.log_pos (by norm_num : (1:ℝ)<2)).le).trans (local_cost hn)

theorem budget {d : X → ℕ} {a : X → ℝ} {B : ℝ}
    (low : ∀ i, 2 ≤ d i) (nn : ∀ i, 0 ≤ a i) (total : ∑ i, a i ≤ B)
    (entropy : ∑ i, cost (d i) ≤ ∑ i, (d i:ℝ)*a i)
    (j : X) (top : ∀ i, d i ≤ d j) :
    (d j:ℝ) ≤ 1+Real.exp B ∧
      (∑ i, ((d i:ℝ)-2))*Real.log 2 ≤ (1+Real.exp B)*B := by
  have pos : (2:ℝ) ≤ d j := by exact_mod_cast low j
  have hB : 0 ≤ B := (sum_nonneg fun i _ => nn i).trans total
  have bound : ∑ i, cost (d i) ≤ (d j:ℝ)*B := by
    apply entropy.trans
    calc
      _ ≤ ∑ i, (d j:ℝ)*a i := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast top i) (nn i)
      _ ≤ _ := by rw [← mul_sum];exact mul_le_mul_of_nonneg_left total (by positivity)
  have hj : cost (d j) ≤ (d j:ℝ)*B :=
    (single_le_sum (f:=fun i => cost (d i)) (fun i _ => cost_nn (low i)) (mem_univ j)).trans bound
  have topB : (d j:ℝ) ≤ 1+Real.exp B := by
    have hlog : Real.log ((d j:ℝ)-1) ≤ B :=
      le_of_mul_le_mul_left hj (by linarith : 0 < (d j:ℝ))
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by linarith : 0 < (d j:ℝ)-1)] at h
    linarith only [h]
  refine ⟨topB,?_⟩
  rw [sum_mul]
  exact (sum_le_sum fun i _ => local_cost (low i)).trans
    (bound.trans (mul_le_mul_of_nonneg_right topB hB))

theorem log_product {u : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hu : ∀ i, 0 < u i) (prod : η ≤ ∏ i, u i) :
    ∑ i, Real.log ((u i)⁻¹) ≤ Real.log (η⁻¹) := by
  have h := Real.log_le_log hη prod
  rw [Real.log_prod (fun i _ => (hu i).ne')] at h
  simp only [Real.log_inv,sum_neg_distrib]
  linarith only [h]

theorem path_budget {u : X → ℝ} {η : ℝ}
    (hu : ∀ i, 0 < u i) (le : ∀ i, u i ≤ 1) (prod : η ≤ ∏ i, u i)
    (S : Finset X) : η ≤ ∏ i ∈ S, u i := by
  classical
  apply prod.trans
  rw [← prod_sdiff (subset_univ S)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => (hu i).le)
    (prod_le_one (fun i _ => (hu i).le) (fun i _ => le i))

theorem uniform {γ : ℝ} (hg : 0 ≤ γ) {n : ℕ} (hn : 0 < n) :
    Real.exp (-γ) ≤ ((1+γ/(n:ℝ))⁻¹)^n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ)<1+γ/n := by positivity
  have hl := Real.log_le_sub_one_of_pos hp
  have mult := mul_le_mul_of_nonneg_left hl h.le
  have hz : (n:ℝ)*(γ/n) = γ := mul_div_cancel₀ _ h.ne'
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,
    Real.log_pow,Real.log_inv]
  linarith only [mult,hz]

omit [Fintype X] in
theorem return_to_strengths {η : ℝ} (hη : 0 < η) (S : Finset X)
    (q w a : X → ℝ) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, 0 ≤ a i) (total : η ≤ ∏ i ∈ S, w i)
    (n : ℕ) (hn : 0 < n) (hnS : S.card ≤ n)
    (bound : ∀ i ∈ S, w i*q i ≤ (1+2/(n:ℝ))*a i) :
    (∏ i ∈ S, q i) ≤ Real.exp 2 / η * ∏ i ∈ S, a i := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h2 := uniform (by norm_num : (0:ℝ) ≤ 2) hn
  have hR : (1+2/(n:ℝ))^S.card ≤ Real.exp 2 := by
    rw [Real.exp_neg,inv_pow] at h2
    have hh : 1 ≤ (1+2/(n:ℝ)) := by linarith [show (0:ℝ) < 2/n by positivity]
    exact (pow_le_pow_right₀ hh hnS).trans
      ((inv_le_inv₀ (Real.exp_pos _) (by positivity)).mp h2)
  rw [div_mul_eq_mul_div,le_div_iff₀ hη,mul_comm _ η]
  calc
    _ ≤ (∏ i ∈ S, w i)*(∏ i ∈ S, q i) :=
      mul_le_mul_of_nonneg_right total (prod_nonneg fun i _ => hq i)
    _ ≤ ∏ i ∈ S, (1+2/(n:ℝ))*a i := by
      rw [← prod_mul_distrib]
      exact prod_le_prod (fun i _ => mul_nonneg (hw i) (hq i)) bound
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const]
      exact mul_le_mul_of_nonneg_right hR (prod_nonneg fun i _ => ha i)

end Rising.Discount
end
