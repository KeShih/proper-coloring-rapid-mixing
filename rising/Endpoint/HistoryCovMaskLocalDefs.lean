import Endpoint.HistoryCovDraw

/-! # Disjoint masks for the score numerator, summands and denominator -/

open Finset
noncomputable section
namespace Endpoint.JointReport

open ReportLaw

variable {V C W : Type*} [DecidableEq V] [Fintype W] {s : Finset V} {ρ : ℝ}

namespace Draw

variable (D : Draw s ρ W)

def Separated (n : ℕ) : Prop :=
  ∀ w, D.μ w ≠ 0 → ∀ j < n,
    Disjoint (D.Q w) (D.R w j) ∧ Disjoint (D.R w n) (D.R w j) ∧
      ∀ k < j, Disjoint (D.R w k) (D.R w j)

def Reads (n : ℕ) (Z : (V → Option C) → W → ℝ) : Prop :=
  ∀ w, D.μ w ≠ 0 → ∀ x x', (∀ v ∈ D.R w n, x v = x' v) → Z x w = Z x' w

end Draw

theorem categorical_separated [Fintype V] (s : Finset V) (hρ : 0 ≤ ρ)
    (hρ' : 9 * ρ ≤ 1/8) : (categorical s hρ hρ').Separated 8 := by
  intro w _ j hj
  obtain ⟨hQ,hR⟩ := categorical_disjoint s hρ hρ' w
  exact ⟨hQ j, hR 8 (by decide) j (by omega) (by omega),
    fun k hk => hR k (by omega) j (by omega) (by omega)⟩

end Endpoint.JointReport
end
