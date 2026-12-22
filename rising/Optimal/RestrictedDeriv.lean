import Optimal.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Finset

namespace Optimal

/-- The first two derivatives of the product weight along an affine segment.
The normalization of each summand in `g` matches the test function in `TiltSI`. -/
theorem tilt_derivs {ι : Type} (s : Finset ι) (b v ρ : ι → ℝ) (t : ℝ)
    (hpos : ∀ i ∈ s, 0 < b i + t * v i) (hp : ∀ i ∈ s, 0 < ρ i) :
    let W := fun r : ℝ => ∏ i ∈ s, (b i + r * v i) ^ ρ i
    let u := fun (r : ℝ) (i : ι) => ρ i * v i / (b i + r * v i)
    let g := fun r => ∑ i ∈ s, u r i
    HasDerivAt W (W t * g t) t ∧
      HasDerivAt (fun r => W r * g r)
        (W t * (g t)^2 - W t * ∑ i ∈ s, (u t i)^2 / ρ i) t := by
  classical
  intro W u g
  let F := fun i (r : ℝ) => (b i + r * v i) ^ ρ i
  have hd (i : ι) : HasDerivAt (fun r => b i + r * v i) (v i) t :=
    (hasDerivAt_mul_const (v i)).const_add (b i)
  have hF : ∀ i ∈ s, HasDerivAt (F i) (F i t * u t i) t := by
    intro i hi
    apply ((hd i).rpow_const (p := ρ i) (.inl (hpos i hi).ne')).congr_deriv
    dsimp only [F, u]
    rw [Real.rpow_sub_one (hpos i hi).ne']
    ring
  have hW : HasDerivAt W (W t * g t) t := by
    apply (HasDerivAt.fun_finsetProd hF).congr_deriv
    dsimp only [g]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [smul_eq_mul, ← mul_assoc, prod_erase_mul _ (fun j => F j t) hi]
  have hu : ∀ i ∈ s, HasDerivAt (fun r => u r i) (-(u t i ^ 2 / ρ i)) t := by
    intro i hi
    apply ((hasDerivAt_const t (ρ i * v i)).fun_div (hd i) (hpos i hi).ne').congr_deriv
    dsimp only [u]
    have hρ := (hp i hi).ne'
    field_simp [hρ, (hpos i hi).ne']
    ring
  have hg := HasDerivAt.fun_sum hu
  rw [sum_neg_distrib] at hg
  refine ⟨hW, (hW.fun_mul hg).congr_deriv ?_⟩
  dsimp only [g]
  ring

end Optimal
