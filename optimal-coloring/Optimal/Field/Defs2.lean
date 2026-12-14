import Optimal.Base

open Finset ColoringFiveQuarters
noncomputable section
namespace Optimal.Field

def ListFieldSI : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} {A : V → Finset ℕ} {h u : V → ℕ → ℝ} {ρ : V → ℝ},
    (∀ i, A i ⊆ range q) → (Ω G A).Nonempty →
    (∀ i, ∀ a ∈ A i, 0 < h i a ∧ h i a ≤ 1) →
    (∀ i, 0 < ρ i ∧ ρ i * (∑ a ∈ A i, h i a) ≤ (∑ a ∈ A i, h i a) - G.degree i) →
    let g := fun x : V → ℕ => ∑ i, u i (x i)
    let W := wt univ h
    (∑ x ∈ Ω G A, W x * g x ^ 2) * (∑ x ∈ Ω G A, W x) - (∑ x ∈ Ω G A, W x * g x)^2 ≤
      (∑ x ∈ Ω G A, W x * ∑ i, (u i (x i)) ^ 2 / ρ i) * (∑ x ∈ Ω G A, W x)

end Optimal.Field
