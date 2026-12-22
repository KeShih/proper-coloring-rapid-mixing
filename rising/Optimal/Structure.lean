import Optimal.Base
open Finset ColoringFiveQuarters Endpoint.Pinning
noncomputable section
namespace Optimal
variable {V : Type} [Fintype V] [DecidableEq V]
def PinnedAT (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (s : Finset V)
    (σ : V → ℕ) (D : V → ℝ) : Prop :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x) →
    ent (pinned G (unifList q) s σ) f ≤ ∑ j ∈ s, D j * site G q (pinned G (unifList q) s σ) j f
end Optimal
