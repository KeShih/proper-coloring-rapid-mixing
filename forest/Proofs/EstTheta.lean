import Proofs.EstSplit

/-!
# Est: the `θ/2` lower bound on a repaired weight

Lemma 11.3 of `paper/v4/main.tex` (`\label{count:weighted}`) needs: if the
factors incurred at a repaired site satisfy `b_j ∈ [θ,1]` and
`∑_j (1 - b_j) ≤ 1 + θΔ`, with `θ(Δ+1) ≤ 1/2`, then

`∏_j b_j ≥ θ(2 - θ - ∑_j (1 - b_j)) ≥ θ/2`.

The manuscript proves the first inequality by noting that both sides are affine
in each coordinate, so it suffices to check the corners of `[θ,1]^T`, where it
becomes Bernoulli's inequality.  The same affineness drives the induction here,
one coordinate at a time: the difference is affine in `b a` with slope
`∏_{T'} b - θ`, so it is minimised at `b a = θ` when the slope is nonnegative
(and then `Proofs/EstSplit.lean`'s `one_sub_sum_le_prod` finishes) and at `b a = 1` otherwise (and then
the induction hypothesis finishes).  No corner enumeration and no Bernoulli
inequality are needed.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est

/-- **The affine bound.**  Every factor in `[θ,1]` contributes, and the product
is at least `θ (2 - θ - ∑ (1 - b j))`. -/
theorem theta_affine_le_prod {ι : Type*} (T : Finset ι) (θ : ℚ) (hθ0 : 0 < θ)
    (b : ι → ℚ) (hb : ∀ j ∈ T, θ ≤ b j ∧ b j ≤ 1) :
    θ * (2 - θ - ∑ j ∈ T, (1 - b j)) ≤ ∏ j ∈ T, b j := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, sub_zero]
    nlinarith [sq_nonneg (1 - θ)]
  | @insert c T' hc ih =>
    have hb' : ∀ j ∈ T', θ ≤ b j ∧ b j ≤ 1 := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hIH := ih hb'
    obtain ⟨hcθ, hc1⟩ := hb c (Finset.mem_insert_self _ _)
    -- `P'` and `S'` over the smaller set
    have hP0 : 0 ≤ ∏ j ∈ T', b j :=
      Finset.prod_nonneg (fun j hj => le_trans hθ0.le (hb' j hj).1)
    have hhelp : 1 - ∑ j ∈ T', (1 - b j) ≤ ∏ j ∈ T', b j := by
      have := one_sub_sum_le_prod T' (fun j => 1 - b j)
        (fun j hj => by linarith [(hb' j hj).2])
        (fun j hj => by linarith [le_trans hθ0.le (hb' j hj).1])
      simpa using this
    rw [Finset.sum_insert hc, Finset.prod_insert hc]
    rcases le_total θ (∏ j ∈ T', b j) with hcase | hcase
    · -- slope nonnegative: the minimum is at `b c = θ`
      nlinarith [mul_nonneg (sub_nonneg.mpr hcθ) (sub_nonneg.mpr hcase)]
    · -- slope negative: the minimum is at `b c = 1`
      nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hcase)]

/-- **The form Lemma 11.3 uses.** -/
theorem half_theta_le_prod {ι : Type*} (T : Finset ι) (θ Δ : ℚ) (hθ0 : 0 < θ)
    (hΔ : θ * (Δ + 1) ≤ 1 / 2) (b : ι → ℚ)
    (hb : ∀ j ∈ T, θ ≤ b j ∧ b j ≤ 1)
    (hsum : ∑ j ∈ T, (1 - b j) ≤ 1 + θ * Δ) :
    θ / 2 ≤ ∏ j ∈ T, b j := by
  refine le_trans ?_ (theta_affine_le_prod T θ hθ0 b hb)
  nlinarith

end Forest.Est
