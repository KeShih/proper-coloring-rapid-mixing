import SpareOne.Coercivity
import SpareOne.GapComparison
import SpareOne.Kernel
import SpareOne.Nonempty

/-! # Spectral gap of the lazy single-tree flip sampler -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The single-tree kernel assigns every inversion the same transition
probability. The tree estimate therefore gives a uniform gap on all lists
with at least one spare color. -/
theorem kernel_gap (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (q : ℕ) (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) (ht : TreeBound G L) :
    HasChainGap (Ω G L) (kernel G L q) (1 / (2 * (Fintype.card V : ℝ) * q)) :=
  gap_of_tree_weight ht (nonempty hL) (one_le_spare hL univ)
    (kernel_isRevPSD G L q hs hq) (by positivity)
    (fun _ _ _ _ h => (kernel_of_treeFlip G L q h).ge)

end SpareOne
