import Optimal.Base
import Optimal.RestrictedScale
import Optimal.RestrictedDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A restricted product bound from tilted spectral independence

We interpolate each coordinate from its mean to its target value. This gives a
zero initial derivative for the partition sum. Spectral independence along
the segment makes the logarithmic derivative nonincreasing.
-/

open Finset ColoringFiveQuarters

noncomputable section
namespace Optimal

private theorem segment_antitone (f g : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ 0) :
    AntitoneOn f (Set.Icc 0 1) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (f' := g)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hs t (interior_subset ht))

private theorem segment_bound (f g h : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < f t)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (hconc : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t * f t ≤ (g t)^2)
    (hzero : g 0 = 0) : f 1 ≤ f 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlog : AntitoneOn (fun t => g t / f t) (Set.Icc 0 1) := by
    apply segment_antitone _ (fun t => (h t * f t - g t * g t) / (f t)^2)
    · exact fun t ht => (hdd t ht).fun_div (hd t ht) (hf t ht).ne'
    · intro t ht
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      rw [← sq]
      exact sub_nonpos.mpr (hconc t ht)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ 0 := by
    intro t ht
    have hs : g t / f t ≤ g 0 / f 0 := hlog h0 ht ht.1
    rw [hzero, zero_div, div_le_iff₀ (hf t ht), zero_mul] at hs
    exact hs
  exact segment_antitone f g hd hg h0 h1 zero_le_one

private theorem segment_pos {b x t : ℝ} (hb : 0 < b) (hx : 0 < x)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < b + t * (x - b) := by
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hb.le, mul_pos h hx]

/-- Taking the reciprocal power turns the field constraint into a linear inequality. -/
private theorem segment_ratio {a p b x y t : ℝ} (ha : 0 < a ∧ a ≤ 1)
    (hp : 0 < p) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hr : a * x ^ p ≤ y ^ p) :
    a * (b + t * (x - b)) ^ p ≤ (b + t * (y - b)) ^ p := by
  have hxp := Real.rpow_pos_of_pos hx p
  have hroot := Real.rpow_le_rpow (mul_nonneg ha.1.le hxp.le) hr (inv_nonneg.mpr hp.le)
  rw [Real.mul_rpow ha.1.le hxp.le, Real.rpow_rpow_inv hx.le hp.ne',
    Real.rpow_rpow_inv hy.le hp.ne'] at hroot
  have hc := Real.rpow_le_one ha.1.le ha.2 (inv_nonneg.mpr hp.le)
  have hlin : a ^ p⁻¹ * (b + t * (x - b)) ≤ b + t * (y - b) := by
    have hbase := mul_le_of_le_one_left
      (mul_nonneg (sub_nonneg.mpr ht.2) hb.le) hc
    linarith only [hbase, mul_le_mul_of_nonneg_left hroot ht.1]
  have hseg := (segment_pos hb hx ht).le
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ha.1.le _) hseg) hlin hp.le
  rwa [Real.mul_rpow (Real.rpow_nonneg ha.1.le _) hseg, Real.rpow_inv_rpow ha.1.le hp.ne'] at hpow

variable {V : Type} {T : Finset (V → ℕ)} {s : Finset V} {α ρ : V → ℝ}

/-- Tilted spectral independence implies the product bound for fields
satisfying the prescribed coordinate ratios. -/
theorem restricted_of_si (hT : T.Nonempty)
    (ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1) (hp : ∀ i ∈ s, 0 < ρ i ∧ ρ i ≤ 1)
    (hsi : TiltSI T s α ρ) : Restricted T s α ρ := by
  intro z hz hr
  let b := fun i => finE T (fun x => z i (x i))
  let v := fun i a => z i a - b i
  let w := fun (t : ℝ) i a => (b i + t * v i a) ^ ρ i
  let u := fun (t : ℝ) i a => ρ i * v i a / (b i + t * v i a)
  let W := fun t => wt s (w t)
  let g := fun t (x : V → ℕ) => ∑ i ∈ s, u t i (x i)
  let d := fun t (x : V → ℕ) => ∑ i ∈ s, (u t i (x i))^2 / ρ i
  let F := fun t => ∑ x ∈ T, W t x
  let G := fun t => ∑ x ∈ T, W t x * g t x
  let H := fun t => ∑ x ∈ T, (W t x * (g t x)^2 - W t x * d t x)
  have hn : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hT)
  have hb : ∀ i ∈ s, 0 < b i := by
    intro i hi
    exact div_pos (sum_pos (hz i hi) hT) hn
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : V) (hi : i ∈ s)
      (x : V → ℕ) (hx : x ∈ T) : 0 < b i + t * v i (x i) :=
    segment_pos (hb i hi) (hz i hi x hx) ht
  have hw (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∀ i ∈ s, ∀ x ∈ T, 0 < w t i (x i) :=
    fun i hi x hx => Real.rpow_pos_of_pos (hseg t ht i hi x hx) _
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < F t :=
    fun t ht => sum_pos (fun x hx => prod_pos fun i hi => hw t ht i hi x hx) hT
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : V → ℕ) (hx : x ∈ T) :
      HasDerivAt (fun r => W r x) (W t x * g t x) t ∧
      HasDerivAt (fun r => W r x * g r x) (W t x * (g t x)^2 - W t x * d t x) t :=
    tilt_derivs s b (fun i => v i (x i)) ρ t
      (fun i hi => hseg t ht i hi x hx) (fun i hi => (hp i hi).1)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (G t) t :=
    fun t ht => HasDerivAt.fun_sum fun x hx => (hderiv t ht x hx).1
  have hdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (H t) t :=
    fun t ht => HasDerivAt.fun_sum fun x hx => (hderiv t ht x hx).2
  have hconc : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t * F t ≤ (G t)^2 := by
    intro t ht
    have hr' : ∀ i ∈ s, ∀ x ∈ T, ∀ y ∈ T, α i * w t i (x i) ≤ w t i (y i) :=
      fun i hi x hx y hy => segment_ratio (ha i hi) (hp i hi).1 (hb i hi)
        (hz i hi x hx) (hz i hi y hy) ht (hr i hi x hx y hy)
    unfold H
    rw [sum_sub_distrib, sub_mul, sub_le_comm]
    exact tiltSI_rescale hT hsi (w t) (hw t ht) hr' (u t)
  have hzero : G 0 = 0 := by
    have hcenter (i : V) : ∑ x ∈ T, v i (x i) = 0 := by
      unfold v
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      exact sub_eq_zero.mpr (mul_div_cancel₀ _ hn.ne').symm
    simp only [G, W, wt, w, g, u, zero_mul, add_zero]
    rw [← mul_sum, sum_comm]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i hi
    rw [← sum_div, ← mul_sum, hcenter, mul_zero, zero_div]
  have hbound := div_le_div_of_nonneg_right (segment_bound F G H hF hd hdd hconc hzero) hn.le
  simpa only [F, W, wt, w, v, one_mul, add_sub_cancel, zero_mul, add_zero,
    sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne', b, finE] using hbound

end Optimal
