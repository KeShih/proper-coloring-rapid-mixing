import Optimal.Cut
open Finset ColoringFiveQuarters Endpoint.Pinning
noncomputable section
namespace Optimal
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Weighted entropy projection for every connected set of unpinned vertices. -/
def LocalEI (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (c S : ℝ) : Prop :=
  ∀ (s : Finset V) (σ : V → ℕ), σ ∈ Ω G (unifList q) → NoCut G s → 1 < s.card →
    ∃ r : V → ℝ, EI (pinned G (unifList q) s σ) s r ∧
      (∀ i ∈ s, c ≤ r i) ∧ (∀ i ∈ s, 1 - r i ≤ 8 * Real.sqrt ((liveDeg G s i : ℝ) / S))

end Optimal
