import ReportKernel

/-!
# The variance comparison for a reporting schedule

This lemma combines the flux identities, the two differential inequalities
and the posterior-resampling identity. It is a conditional comparison.
It does not construct the instance-dependent path or its oscillation bounds.
-/

open Finset Set
noncomputable section
namespace Rising.Flow

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] [DecidableEq Y]
variable {μ : X → ℝ} {Q : X → Y → ℝ}

def variance (μ f : X → ℝ) := second μ f - (∑ x, μ x * f x)^2

omit [DecidableEq Y] in
theorem initial {P M : ℝ → Y → ℝ} {B u : ℝ} (hp : ∑ y, P 0 y = 1)
    (hm : ∀ y, M 0 y = P 0 y * u) :
    residual B P M 0 = B - u^2 := by
  have he (y) : (M 0 y)^2 / P 0 y = P 0 y * u^2 := by
    rw [hm]
    by_cases hy : P 0 y = 0
    · simp [hy]
    · field_simp
  unfold residual
  simp_rw [he]
  rw [← sum_mul,hp,one_mul]

/-- A finite reporting scheme with controlled loss gives a polynomial
Poincaré comparison for its final two-stage update. -/
theorem Channel.comparison (h : Channel μ Q) (a b : E → Y) (w : ℝ → E → ℝ)
    (P M : ℝ → Y → ℝ) (f : X → ℝ)
    {m C : ℝ} {k : ℕ} (hm : 0 ≤ m) (hk : 2*C ≤ (k:ℝ) + 1)
    (hp₀ : ∑ y, P 0 y = 1)
    (hm₀ : ∀ y, M 0 y = P 0 y * ∑ x, μ x * f x)
    (hp₁ : P 1 = mass μ Q) (hm₁ : M 1 = moment μ Q f)
    (hc : ContinuousOn (residual (second μ f) P M) (Icc 0 1))
    (hv : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ residual (second μ f) P M t)
    (hpos : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, 0 < P t y)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, HasDerivAt (fun s => P s y) (divg a b (w t) y) t)
    (hM : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, HasDerivAt (fun s => M s y)
      (divg a b (fun e => w t e * ratio (P t) (M t) (b e)) y) t)
    (h₁ : ∀ t ∈ Ioo (0:ℝ) 1, loss a b (w t) (ratio (P t) (M t)) ≤
      C*m*residual (second μ f) P M t)
    (h₂ : ∀ t ∈ Ioo (0:ℝ) 1, t*loss a b (w t) (ratio (P t) (M t)) ≤
      C*residual (second μ f) P M t) :
    variance μ f ≤ (1+m)^(k+1) * energy μ (chain μ Q) f := by
  have he := polynomial_bound (L := fun t => loss a b (w t) (ratio (P t) (M t)))
    hm hk hc hv (fun t ht => derivative a b (w t) P M _ _ (hpos t ht) (hp t ht) (hM t ht))
    h₁ h₂
  rw [initial hp₀ hm₀] at he
  unfold residual at he
  rw [hp₁,hm₁] at he
  rw [h.energy_eq]
  exact he

end Rising.Flow
end
