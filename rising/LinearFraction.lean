import JointIntervals

/-!
# Positive linear fractions and the width of a ratio interval

The path of unnormalized laws is p(x) exp(t g(x)). The derivative
of the log ratio of two positive linear forms is a difference of
expectations under the two row tilts.
-/

open Finset Real
open Rising.Rows
noncomputable section
namespace Rising.Intervals

variable {X : Type*} [Fintype X]
def total (p g : X → ℝ) (t : ℝ) := ∑ x, p x * exp (t*g x)
def law (p g : X → ℝ) (t : ℝ) (x : X) := p x * exp (t*g x) / total p g t

variable [Nonempty X] {p q A B g : X → ℝ}

theorem total_pos (hp : ∀ x, 0 < p x) (g : X → ℝ) (t : ℝ) : 0 < total p g t :=
  sum_pos (fun x _ => mul_pos (hp x) (exp_pos _)) univ_nonempty

theorem prob (hp : ∀ x, 0 < p x) (g : X → ℝ) (t : ℝ) : Law (law p g t) where
  pos x := div_pos (mul_pos (hp x) (exp_pos _)) (total_pos hp g t)
  prob := by
    unfold law
    rw [← sum_div]
    exact div_self (total_pos hp g t).ne'

theorem log_deriv (hp : ∀ x, 0 < p x) (g : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s => log (total p g s)) (mean (law p g t) g) t := by
  have h (x : X) (_ : x ∈ (univ : Finset X)) :
      HasDerivAt (fun s : ℝ => p x * exp (s*g x))
        (p x * (exp (t*g x)*g x)) t := by
    simpa using (((hasDerivAt_id' t).mul_const (g x)).exp.const_mul (p x))
  have h' := (HasDerivAt.fun_sum h).log (total_pos hp g t).ne'
  have he : mean (law p g t) g = (∑ x, p x * (exp (t*g x)*g x)) / total p g t := by
    unfold mean law
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact h'

theorem change (hp : ∀ x, 0 < p x) (hb : ∀ x, 0 < B x)
    (A g : X → ℝ) (t : ℝ) :
    changed (law (fun x => p x * B x) g t) (fun x => A x/B x) =
      law (fun x => p x * A x) g t := by
  have ht := total_pos (fun x => mul_pos (hp x) (hb x)) g t
  have h (x : X) : law (fun x => p x * B x) g t x * (A x/B x) =
      p x*A x*exp (t*g x) / total (fun x => p x * B x) g t := by
    unfold law
    have h' := hb x
    field_simp
  funext x
  unfold changed mean
  simp only [h,← sum_div]
  change _ / (total _ _ _ / total _ _ _) = _
  rw [div_div_div_cancel_right₀ ht.ne']
  rfl

def rowRatio (A B p : X → ℝ) := (∑ x, p x * A x) / ∑ x, p x * B x

theorem log_tilt (hp : ∀ x, 0 < p x) (ha : ∀ x, 0 < A x) (hb : ∀ x, 0 < B x)
    {l r u : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (hc : ∀ x, l^2 ≤ A x/B x ∧ A x/B x ≤ r^2)
    (hu : 0 ≤ u) (hg : osc g u) :
    log (total (fun x => p x * A x) g 1) - log (total (fun x => p x * B x) g 1) -
      (log (total (fun x => p x * A x) g 0) - log (total (fun x => p x * B x) g 0)) ≤
      (r-l)/(r+l)*u := by
  let pa x := p x * A x
  let pb x := p x * B x
  let f (t : ℝ) := log (total pa g t) - log (total pb g t)
  let f' (t : ℝ) := mean (law pa g t) g - mean (law pb g t) g
  have hpa : ∀ x, 0 < pa x := fun x => mul_pos (hp x) (ha x)
  have hpb : ∀ x, 0 < pb x := fun x => mul_pos (hp x) (hb x)
  have hd (t : ℝ) : HasDerivAt f (f' t) t :=
    (log_deriv hpa g t).sub (log_deriv hpb g t)
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one hcont.continuousOn
    (fun x _ => hd x)
  rw [sub_zero,div_one] at ht
  change f 1 - f 0 ≤ _
  rw [← ht]
  have h := (prob hpb g t).change_osc hl hr hc g hu hg
  change mean (changed (law (fun x => p x*B x) g t) (fun x => A x/B x)) g - _ ≤ _ at h
  rw [change hp hb A g t] at h
  exact h

theorem contraction (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (ha : ∀ x, 0 < A x) (hb : ∀ x, 0 < B x)
    {l r u : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (hc : ∀ x, l^2 ≤ A x/B x ∧ A x/B x ≤ r^2)
    (hu : 0 ≤ u) (hg : osc (fun x => log (q x / p x)) u) :
    log (rowRatio A B q) - log (rowRatio A B p) ≤ (r-l)/(r+l)*u := by
  let g x := log (q x/p x)
  have h1 (a : X → ℝ) :
      total (fun x => p x * a x) g 1 = ∑ x, q x * a x := by
    refine sum_congr rfl fun x _ => ?_
    dsimp [g]
    rw [one_mul,Real.exp_log (div_pos (hq x) (hp x))]
    have hx := hp x
    field_simp
  have h0 (a : X → ℝ) :
      total (fun x => p x * a x) g 0 = ∑ x, p x * a x := by simp [total]
  have ht := log_tilt hp ha hb hl hr hc hu (g := g) hg
  rw [h1,h1,h0,h0] at ht
  have hh {a b : X → ℝ} (ha' : ∀ x, 0 < a x) (hb' : ∀ x, 0 < b x) :
      (∑ x, a x*b x) ≠ 0 :=
    (sum_pos (fun x _ => mul_pos (ha' x) (hb' x)) univ_nonempty).ne'
  rw [rowRatio,rowRatio,Real.log_div (hh hq ha) (hh hq hb),
      Real.log_div (hh hp ha) (hh hp hb)]
  exact ht

end Rising.Intervals
end

