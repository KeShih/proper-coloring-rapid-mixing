import Proofs.RRBase

/-! The statement of the restriction criterion, uniform in the size of the system. -/
set_option autoImplicit false
noncomputable section
namespace Forest.RR

/-- The constant in entropic independence. -/
def eiCost (T K : ℝ) : ℝ := 1 + (1 + K/2) * (2 * Real.exp 2 * K^2 * T^2)

/-- Uniform tensorization and mixing from the local hypotheses. The constant depends on
T, K, b and L only. -/
def Criterion : Prop :=
  ∀ T K b L : ℝ, 1 ≤ T → 1 ≤ K → 0 < b → b ≤ 1 → 0 ≤ L → ∃ C : ℝ, 0 < C ∧
    ∀ (n q : ℕ) (W : Weight n q) (J : Fin n → Fin n → ℝ), Local W J T K b L →
      pinnedBounds W C

end Forest.RR
