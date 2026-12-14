import Optimal.Base

/-!
# Entropic independence from a product inequality

Use the one-coordinate conditional means, divided by the common mean, as the
test functions in the product inequality. Only points of positive density
require taking a logarithm of the product.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal
namespace Dual

variable {α β : Type*} [DecidableEq β] {T : Finset α} {f : α → ℝ}

lemma mean_pos (hT : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) (hp : ∃ x ∈ T, 0 < f x) :
    0 < finE T f := by
  exact div_pos (sum_pos' hf hp) (Nat.cast_pos.mpr (card_pos.mpr hT))

lemma ent_log (T : Finset α) (f : α → ℝ) :
    ent T f = finE T (fun x => (Real.log (f x) - Real.log (finE T f)) * f x) := by
  simp_rw [sub_mul, finE_sub, finE_smul]
  simp only [ent, phi, mul_comm]

/-- A one-coordinate function pairs equally with the density and its
conditional mean. This identity also holds where that mean vanishes. -/
lemma ent_given (T : Finset α) (X : α → β) (f : α → ℝ) :
    ent T (given T X f) =
      finE T (fun x => (Real.log (given T X f x) - Real.log (finE T f)) * f x) := by
  rw [ent_log, finE_given]
  let u := fun x => Real.log (given T X f x) - Real.log (finE T f)
  change finE T (fun x => u x * given T X f x) = finE T (fun x => u x * f x)
  rw [← finE_given T X (fun x => u x * f x)]
  refine finE_congr _ fun x _ => ?_
  unfold given
  rw [← finE_smul]
  refine finE_congr _ fun y hy => ?_
  have h : X y = X x := (mem_filter.mp hy).2
  simp only [u, given, h]

lemma weighted_mean {ι : Type*} (T : Finset α) (s : Finset ι) (r : ι → ℝ)
    (F : ι → α → ℝ) :
    ∑ i ∈ s, r i * finE T (F i) = finE T (fun x => ∑ i ∈ s, r i * F i x) := by
  simp_rw [← finE_smul]
  unfold finE
  rw [sum_comm, sum_div]

/-- The tangent bound for the logarithm, applied on the positive support. -/
lemma log_bound {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    Real.log p * b ≤ (Real.log b - Real.log a) * b + (a * p - b) := by
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hp) hb)) hb.le
  rw [Real.log_div (mul_pos ha hp).ne' hb.ne', Real.log_mul ha.ne' hp.ne',
    sub_mul _ 1, div_mul_cancel₀ _ hb.ne'] at h
  linarith

lemma pointwise {ι : Type*} {s : Finset ι} {r g : ι → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hpos : 0 < b → ∀ i ∈ s, 0 < g i) :
    ∑ i ∈ s, r i * ((Real.log (g i) - Real.log a) * b) ≤
      (Real.log b - Real.log a) * b + (a * ∏ i ∈ s, (g i / a) ^ r i - b) := by
  rcases hb.eq_or_lt with h | h
  · subst b
    simp only [mul_zero, sum_const_zero, zero_add, sub_zero]
    exact mul_nonneg ha.le (prod_nonneg fun i hi =>
      Real.rpow_nonneg (div_nonneg (hg i hi) ha.le) _)
  have ht : ∀ i ∈ s, 0 < (g i / a) ^ r i :=
    fun i hi => Real.rpow_pos_of_pos (div_pos (hpos h i hi) ha) _
  refine le_trans (le_of_eq ?_) (log_bound ha h (prod_pos ht))
  rw [Real.log_prod (fun i hi => (ht i hi).ne'), sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [Real.log_rpow (div_pos (hpos h i hi) ha), Real.log_div (hpos h i hi).ne' ha.ne',
    mul_assoc]

end Dual

open Optimal.Dual

/-- A normalized product inequality implies weighted entropic independence. -/
theorem ei_of_product {V : Type} [Fintype V] [DecidableEq V]
    {T : Finset (V → ℕ)} {s : Finset V} {r : V → ℝ}
    (hT : T.Nonempty) (hr : ∀ i ∈ s, 0 < r i) (h : ProductBound T s r) : EI T s r := by
  intro f hf
  let a := finE T f
  let g := fun (i : V) (c : ℕ) => finE (T.filter fun x => x i = c) f
  let F := fun (i : V) (x : V → ℕ) => (Real.log (g i (x i)) - Real.log a) * f x
  have hF (i : V) : ent T (given T (fun x => x i) f) = finE T (F i) :=
    ent_given T (fun x => x i) f
  simp_rw [hF]
  rw [weighted_mean, ent_log]
  by_cases hp : ∃ x ∈ T, 0 < f x
  · have ha : 0 < a := mean_pos hT hf hp
    have hg (i : V) (x : V → ℕ) : 0 ≤ g i (x i) :=
      finE_nonneg _ fun y hy => hf y (mem_filter.mp hy).1
    let P := fun x : V → ℕ => ∏ i ∈ s, (g i (x i) / a) ^ r i
    have hP : finE T P ≤ 1 := by
      apply h (fun i c => g i c / a)
        (fun i _ x _ => div_nonneg (hg i x) ha.le)
      intro i _
      change finE T (fun x => given T (fun y => y i) f x / a) = 1
      simp_rw [← inv_mul_eq_div, finE_smul, finE_given]
      exact inv_mul_cancel₀ ha.ne'
    calc
      _ ≤ finE T (fun x => (Real.log (f x) - Real.log a) * f x + (a * P x - f x)) := by
        refine finE_mono T fun x hx => ?_
        refine pointwise (g := fun i => g i (x i)) (r := r) (s := s) ha (hf x hx)
          (fun i _ => hg i x) ?_
        intro hxpos i _
        have hx' : x ∈ T.filter (fun y => y i = x i) := mem_filter.mpr ⟨hx, rfl⟩
        exact mean_pos ⟨x, hx'⟩ (fun y hy => hf y (mem_filter.mp hy).1) ⟨x, hx', hxpos⟩
      _ ≤ _ := by
        rw [finE_add, finE_sub, finE_smul]
        exact add_le_of_nonpos_right (sub_nonpos.mpr (mul_le_of_le_one_right ha.le hP))
  · push Not at hp
    refine finE_mono _ fun x hx => ?_
    have hz := (hf x hx).antisymm (hp x hx)
    rw [← hz, mul_zero]
    exact sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hr i hi).le (by simp [F, ← hz])

end Optimal
