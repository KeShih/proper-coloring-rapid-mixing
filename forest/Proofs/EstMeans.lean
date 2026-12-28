import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Est: products of sample means (the probabilistic core of Lemma `count:partial`)

The paragraph "Estimating the product" in the proof of Lemma `count:partial`
(`paper/v4/main.tex`) multiplies the sample means of `L` ratios `Y_j`, each averaged
over `J` independent samples. With exact samples the estimate is unbiased, and
"since every mean is at least `1/2`, independence and the variance bound give relative
variance at most `∏ (1 + Var Y_j / (J μ_j²)) - 1 ≤ exp(2h/J) - 1`", after which
Chebyshev's inequality bounds the chance of relative error above `a`.

Everything here is abstract finite probability:

* `FinProb Ω` is a probability vector on a finite type, with expectation `E` and
  probability `prob`; `FinProb.pi` is the independent product.
* `FinProb.E_pi_prod`: the expectation of a product of functions of independent
  coordinates is the product of the expectations.
* `FinProb.chebyshev`: Chebyshev's inequality.
* `FinProb.E_mean`, `FinProb.E_mean_sq`: first and second moments of the sample mean of
  `J` i.i.d. copies.
* `product_mean_chebyshev`: the Chebyshev bound for the product of independent sample
  means, with the exact relative variance `∏ (1 + σ²_i / (J μ_i²)) - 1`.
* `product_mean_chebyshev_exp`: the numerical corollary for ratios valued in `[1/2, 1]`,
  with relative variance at most `exp(4 V / J) - 1` where `V` bounds `∑ σ²_i`.
* `FinProb.var_le_of_mem_Icc`: the per-stage variance bound `Var Y ≤ (1 - μ)(μ - 1/2)`
  obtained by averaging `(1 - Y)(Y - 1/2) ≥ 0`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est

/-- A probability vector on a finite type. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

namespace FinProb
variable {Ω : Type*} [Fintype Ω]

/-- Expectation. -/
def E (P : FinProb Ω) (f : Ω → ℝ) : ℝ := ∑ ω, P.p ω * f ω

/-- Probability of an event. -/
def prob (P : FinProb Ω) (S : Ω → Prop) : ℝ := ∑ ω, if S ω then P.p ω else 0

theorem E_const (P : FinProb Ω) (c : ℝ) : P.E (fun _ => c) = c := by
  unfold E
  rw [← Finset.sum_mul, P.sum_one, one_mul]

theorem E_add (P : FinProb Ω) (f g : Ω → ℝ) :
    P.E (fun ω => f ω + g ω) = P.E f + P.E g := by
  unfold E
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem me_E_sub (P : FinProb Ω) (f g : Ω → ℝ) :
    P.E (fun ω => f ω - g ω) = P.E f - P.E g := by
  unfold E
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem E_smul (P : FinProb Ω) (c : ℝ) (f : Ω → ℝ) :
    P.E (fun ω => c * f ω) = c * P.E f := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem E_mul_const (P : FinProb Ω) (f : Ω → ℝ) (c : ℝ) :
    P.E (fun ω => f ω * c) = P.E f * c := by
  unfold E
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem me_E_div_const (P : FinProb Ω) (f : Ω → ℝ) (c : ℝ) :
    P.E (fun ω => f ω / c) = P.E f / c := by
  simp_rw [div_eq_mul_inv]
  exact P.E_mul_const f c⁻¹

theorem me_E_sum (P : FinProb Ω) {κ : Type*} (s : Finset κ) (g : κ → Ω → ℝ) :
    P.E (fun ω => ∑ k ∈ s, g k ω) = ∑ k ∈ s, P.E (g k) := by
  unfold E
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem E_mono (P : FinProb Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : P.E f ≤ P.E g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

theorem me_E_nonneg (P : FinProb Ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.E f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (h ω)

/-- `E[(f - m)²] = E[f²] - 2 m E[f] + m²`. -/
theorem me_E_sq_sub (P : FinProb Ω) (f : Ω → ℝ) (m : ℝ) :
    P.E (fun ω => (f ω - m) ^ 2) = P.E (fun ω => f ω ^ 2) - 2 * m * P.E f + m ^ 2 := by
  unfold E
  have h : ∀ ω, P.p ω * (f ω - m) ^ 2
      = P.p ω * f ω ^ 2 - 2 * m * (P.p ω * f ω) + m ^ 2 * P.p ω := fun ω => by ring
  rw [Finset.sum_congr rfl fun ω _ => h ω, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, mul_one]

/-- Variances are nonnegative. -/
theorem me_var_nonneg (P : FinProb Ω) (Y : Ω → ℝ) :
    0 ≤ P.E (fun x => Y x ^ 2) - P.E Y ^ 2 := by
  have h1 := P.me_E_sq_sub Y (P.E Y)
  have h2 : 0 ≤ P.E (fun x => (Y x - P.E Y) ^ 2) := P.me_E_nonneg fun x => sq_nonneg _
  nlinarith [h1, h2]

theorem me_prob_eq_E (P : FinProb Ω) (S : Ω → Prop) :
    P.prob S = P.E (fun ω => if S ω then 1 else 0) := by
  unfold prob E
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp only
  by_cases h : S ω
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

theorem prob_nonneg (P : FinProb Ω) (S : Ω → Prop) : 0 ≤ P.prob S :=
  Finset.sum_nonneg fun ω _ => by
    by_cases h : S ω
    · rw [if_pos h]; exact P.nonneg ω
    · rw [if_neg h]

theorem prob_le_one (P : FinProb Ω) (S : Ω → Prop) : P.prob S ≤ 1 := by
  rw [← P.sum_one]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : S ω
  · rw [if_pos h]
  · rw [if_neg h]; exact P.nonneg ω

theorem prob_mono (P : FinProb Ω) {S T : Ω → Prop} (h : ∀ ω, S ω → T ω) :
    P.prob S ≤ P.prob T :=
  Finset.sum_le_sum fun ω _ => by
    by_cases hS : S ω
    · rw [if_pos hS, if_pos (h ω hS)]
    · rw [if_neg hS]
      by_cases hT : T ω
      · rw [if_pos hT]; exact P.nonneg ω
      · rw [if_neg hT]

/-- **Chebyshev's inequality.** -/
theorem chebyshev (P : FinProb Ω) (X : Ω → ℝ) (m ε : ℝ) (hε : 0 < ε) :
    P.prob (fun ω => ε < |X ω - m|) ≤ P.E (fun ω => (X ω - m) ^ 2) / ε ^ 2 := by
  rw [me_prob_eq_E, ← me_E_div_const]
  refine P.E_mono fun ω => ?_
  have hε2 : 0 < ε ^ 2 := by positivity
  by_cases h : ε < |X ω - m|
  · rw [if_pos h, le_div_iff₀ hε2, one_mul, ← sq_abs (X ω - m)]
    nlinarith [abs_nonneg (X ω - m)]
  · rw [if_neg h]; positivity

end FinProb

/-- Independent product. -/
def FinProb.pi {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FinProb (Ω i)) : FinProb (∀ i, Ω i) where
  p ω := ∏ i, (P i).p (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (P i).nonneg (ω i)
  sum_one := by
    rw [← Fintype.prod_sum (fun i x => (P i).p x)]
    exact Finset.prod_eq_one fun i _ => (P i).sum_one

theorem FinProb.me_pi_p {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (P : ∀ i, FinProb (Ω i)) (ω : ∀ i, Ω i) :
    (FinProb.pi P).p ω = ∏ i, (P i).p (ω i) := rfl

/-- **Independence**: the expectation of a product of functions of independent coordinates
is the product of the expectations. -/
theorem FinProb.E_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (P : ∀ i, FinProb (Ω i)) (f : ∀ i, Ω i → ℝ) :
    (FinProb.pi P).E (fun ω => ∏ i, f i (ω i)) = ∏ i, (P i).E (f i) := by
  unfold FinProb.E
  rw [Fintype.prod_sum (fun i x => (P i).p x * f i x)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [FinProb.me_pi_p, Finset.prod_mul_distrib]

namespace FinProb
variable {Ω : Type*} [Fintype Ω]

/-- One coordinate of an i.i.d. product has the original law. -/
theorem me_E_pi_coord {κ : Type*} [Fintype κ] [DecidableEq κ] (P : FinProb Ω)
    (g : Ω → ℝ) (t : κ) :
    (FinProb.pi (fun _ : κ => P)).E (fun ω => g (ω t)) = P.E g := by
  have h := FinProb.E_pi_prod (fun _ : κ => P) (fun s x => if s = t then g x else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true] at h
  rw [h]
  have h2 : ∀ s, P.E (fun x => if s = t then g x else 1) = if s = t then P.E g else 1 := by
    intro s
    by_cases hs : s = t
    · simp only [hs, if_true]
    · simp only [hs, if_false, E_const]
  simp only [h2, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- Two distinct coordinates of an i.i.d. product are independent. -/
theorem me_E_pi_coord2 {κ : Type*} [Fintype κ] [DecidableEq κ] (P : FinProb Ω)
    (g h : Ω → ℝ) (t t' : κ) (htt : t ≠ t') :
    (FinProb.pi (fun _ : κ => P)).E (fun ω => g (ω t) * h (ω t')) = P.E g * P.E h := by
  have H := FinProb.E_pi_prod (fun _ : κ => P)
    (fun s x => (if s = t then g x else 1) * (if s = t' then h x else 1))
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at H
  rw [H]
  have h2 : ∀ s, P.E (fun x => (if s = t then g x else 1) * (if s = t' then h x else 1))
      = (if s = t then P.E g else 1) * (if s = t' then P.E h else 1) := by
    intro s
    by_cases h1 : s = t
    · subst h1
      have hs : ¬ s = t' := htt
      simp only [hs, if_true, if_false, mul_one]
    · by_cases h3 : s = t'
      · subst h3
        simp only [h1, if_true, if_false, one_mul]
      · simp only [h1, h3, if_false, mul_one, E_const]
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- The sample mean of `J` i.i.d. copies is unbiased. -/
theorem E_mean (P : FinProb Ω) (f : Ω → ℝ) (J : ℕ) (hJ : 0 < J) :
    (FinProb.pi (fun _ : Fin J => P)).E (fun ω => (∑ t, f (ω t)) / J) = P.E f := by
  rw [me_E_div_const, me_E_sum]
  simp only [me_E_pi_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hJ' : (J : ℝ) ≠ 0 := by positivity
  field_simp

/-- Second moment of the sample mean of `J` i.i.d. copies. -/
theorem E_mean_sq (P : FinProb Ω) (f : Ω → ℝ) (J : ℕ) (hJ : 0 < J) :
    (FinProb.pi (fun _ : Fin J => P)).E (fun ω => ((∑ t, f (ω t)) / J) ^ 2)
      = (P.E f) ^ 2 + (P.E (fun x => f x ^ 2) - (P.E f) ^ 2) / J := by
  have hsq : ∀ ω : Fin J → Ω, ((∑ t, f (ω t)) / J) ^ 2
      = (∑ t, ∑ t', f (ω t) * f (ω t')) / ((J : ℝ) ^ 2) := by
    intro ω
    rw [div_pow, sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [me_E_div_const, me_E_sum]
  simp_rw [me_E_sum]
  have hterm : ∀ t t' : Fin J,
      (FinProb.pi (fun _ : Fin J => P)).E (fun ω => f (ω t) * f (ω t'))
        = P.E f ^ 2 + (if t = t' then P.E (fun x => f x ^ 2) - P.E f ^ 2 else 0) := by
    intro t t'
    by_cases htt : t = t'
    · subst htt
      have h1 := me_E_pi_coord (κ := Fin J) P (fun x => f x * f x) t
      rw [h1, if_pos rfl]
      simp only [sq]
      ring
    · rw [me_E_pi_coord2 P f f t t' htt, if_neg htt]
      ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hJ' : (J : ℝ) ≠ 0 := by positivity
  field_simp

/-- The per-stage variance bound: averaging `(1 - Y)(Y - 1/2) ≥ 0`. -/
theorem var_le_of_mem_Icc (P : FinProb Ω) (Y : Ω → ℝ) (hY : ∀ x, 1 / 2 ≤ Y x ∧ Y x ≤ 1) :
    P.E (fun x => Y x ^ 2) - (P.E Y) ^ 2 ≤ (1 - P.E Y) * (P.E Y - 1 / 2) := by
  have h1 : P.E (fun x => Y x ^ 2) ≤ P.E (fun x => 3 / 2 * Y x + (-1 / 2)) :=
    P.E_mono fun x => by nlinarith [hY x]
  have h2 : P.E (fun x => 3 / 2 * Y x + (-1 / 2)) = 3 / 2 * P.E Y + (-1 / 2) := by
    rw [P.E_add (fun x => 3 / 2 * Y x) (fun _ => -1 / 2), P.E_smul, P.E_const]
  nlinarith [h1, h2]

end FinProb

/-- `∏ (1 + x_i) ≤ exp (∑ x_i)` for nonnegative `x_i`. -/
theorem me_prod_one_add_le_exp {I : Type*} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, (1 + x i) ≤ Real.exp (∑ i, x i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun i _ => by linarith [hx i])
    (fun i _ => by linarith [Real.add_one_le_exp (x i)])

/-- **Chebyshev for a product of independent sample means.** The estimator multiplies,
over `i : I`, the mean of `J` i.i.d. samples of `Y i`; its relative variance is
`∏ (1 + σ²_i / (J μ_i²)) - 1`. -/
theorem product_mean_chebyshev {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    [∀ i, Fintype (Ω i)] (P : ∀ i, FinProb (Ω i)) (Y : ∀ i, Ω i → ℝ) (J : ℕ) (hJ : 0 < J)
    (hμ : ∀ i, 0 < (P i).E (Y i)) (a : ℝ) (ha : 0 < a) :
    (FinProb.pi (fun i => FinProb.pi (fun _ : Fin J => P i))).prob
        (fun ω => a * ∏ i, (P i).E (Y i) <
          |(∏ i, (∑ t, Y i (ω i t)) / J) - ∏ i, (P i).E (Y i)|)
      ≤ ((∏ i, (1 + ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2)
            / (J * (P i).E (Y i) ^ 2))) - 1) / a ^ 2 := by
  have hm0 : 0 < ∏ i, (P i).E (Y i) := Finset.prod_pos fun i _ => hμ i
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  refine (FinProb.chebyshev (FinProb.pi (fun i => FinProb.pi (fun _ : Fin J => P i)))
    (fun ω => ∏ i, (∑ t, Y i (ω i t)) / J) (∏ i, (P i).E (Y i))
    (a * ∏ i, (P i).E (Y i)) (mul_pos ha hm0)).trans (le_of_eq ?_)
  rw [FinProb.me_E_sq_sub]
  have hEM : (FinProb.pi (fun i => FinProb.pi (fun _ : Fin J => P i))).E
      (fun ω => ∏ i, (∑ t, Y i (ω i t)) / J) = ∏ i, (P i).E (Y i) := by
    rw [FinProb.E_pi_prod (fun i => FinProb.pi (fun _ : Fin J => P i))
      (fun i ωi => (∑ t, Y i (ωi t)) / J)]
    exact Finset.prod_congr rfl fun i _ => FinProb.E_mean (P i) (Y i) J hJ
  have hEM2 : (FinProb.pi (fun i => FinProb.pi (fun _ : Fin J => P i))).E
      (fun ω => (∏ i, (∑ t, Y i (ω i t)) / J) ^ 2)
        = ∏ i, ((P i).E (Y i) ^ 2
            + ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2) / J) := by
    simp_rw [← Finset.prod_pow]
    rw [FinProb.E_pi_prod (fun i => FinProb.pi (fun _ : Fin J => P i))
      (fun i ωi => ((∑ t, Y i (ωi t)) / J) ^ 2)]
    exact Finset.prod_congr rfl fun i _ => FinProb.E_mean_sq (P i) (Y i) J hJ
  have hfac : ∏ i, ((P i).E (Y i) ^ 2
        + ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2) / J)
      = (∏ i, (1 + ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2)
            / (J * (P i).E (Y i) ^ 2))) * (∏ i, (P i).E (Y i)) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hμi : (P i).E (Y i) ≠ 0 := (hμ i).ne'
    have hJ0 : (J : ℝ) ≠ 0 := hJ'.ne'
    field_simp
  rw [hEM, hEM2, hfac]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **The numerical corollary.** For ratios valued in `[1/2, 1]` (so every mean is at least
`1/2`) and `∑ Var Y_i ≤ V`, the relative variance is at most `exp (4 V / J) - 1`. -/
theorem product_mean_chebyshev_exp {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    [∀ i, Fintype (Ω i)] (P : ∀ i, FinProb (Ω i)) (Y : ∀ i, Ω i → ℝ) (J : ℕ) (hJ : 0 < J)
    (hY : ∀ i x, 1 / 2 ≤ Y i x ∧ Y i x ≤ 1) (V : ℝ)
    (hV : ∑ i, ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2) ≤ V)
    (a : ℝ) (ha : 0 < a) :
    (FinProb.pi (fun i => FinProb.pi (fun _ : Fin J => P i))).prob
        (fun ω => a * ∏ i, (P i).E (Y i) <
          |(∏ i, (∑ t, Y i (ω i t)) / J) - ∏ i, (P i).E (Y i)|)
      ≤ (Real.exp (4 * V / J) - 1) / a ^ 2 := by
  have hμ : ∀ i, 1 / 2 ≤ (P i).E (Y i) := fun i => by
    have h := (P i).E_mono (f := fun _ => (1 / 2 : ℝ)) (g := Y i) (fun x => (hY i x).1)
    rwa [FinProb.E_const] at h
  have hμpos : ∀ i, 0 < (P i).E (Y i) := fun i => by linarith [hμ i]
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  refine (product_mean_chebyshev P Y J hJ hμpos a ha).trans ?_
  have ha2 : 0 < a ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right ha2]
  have hσ : ∀ i, 0 ≤ (P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2 :=
    fun i => FinProb.me_var_nonneg (P i) (Y i)
  have hx0 : ∀ i, 0 ≤ ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2)
      / (J * (P i).E (Y i) ^ 2) := fun i => div_nonneg (hσ i) (by positivity)
  have hx : ∀ i, ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2)
      / (J * (P i).E (Y i) ^ 2)
        ≤ 4 * ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2) / J := fun i => by
    have hμi := hμpos i
    rw [div_le_div_iff₀ (by positivity) hJ']
    have h4 : 0 ≤ 4 * (P i).E (Y i) ^ 2 - 1 := by nlinarith [hμ i]
    have := mul_nonneg (mul_nonneg (hσ i) hJ'.le) h4
    nlinarith [this]
  have h1 := me_prod_one_add_le_exp
    (fun i => ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2) / (J * (P i).E (Y i) ^ 2))
    hx0
  have h2 : ∑ i, ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2)
      / (J * (P i).E (Y i) ^ 2) ≤ 4 * V / J := by
    calc ∑ i, ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2)
          / (J * (P i).E (Y i) ^ 2)
        ≤ ∑ i, 4 * ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2) / J :=
          Finset.sum_le_sum fun i _ => hx i
      _ = 4 * (∑ i, ((P i).E (fun x => Y i x ^ 2) - (P i).E (Y i) ^ 2)) / J := by
          simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      _ ≤ 4 * V / J := by
          rw [div_le_div_iff_of_pos_right hJ']
          linarith
  have h3 := Real.exp_le_exp.mpr h2
  linarith [h1, h3]

end Forest.Est
