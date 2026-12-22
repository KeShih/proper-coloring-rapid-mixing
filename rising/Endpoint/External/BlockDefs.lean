import Endpoint.OrderProjection
import Endpoint.Routing
import Endpoint.Tree
import Endpoint.Geometry

/-! # Block partitions of an ordinary colouring instance

The ordinary instance has lists `unifList q = fun _ => range q` and
`deg v + 2 ≤ q`. A block partition is a family of pairwise disjoint sets
of sites, each a singleton or a dense island in the sense of
`Endpoint.External.island_gap`: its size is within `0.1%` of `q` and
every site misses at most `q / 1000` other sites of the block.

The mean of block `b` at a proper colouring `x` is the conditional
expectation of `f` given the colours of `x` outside the block,
`Endpoint.Order.project`. The residual instance of a block `S` at an
exterior `x` is the induced graph `Order.inside G S` with the residual
lists `Order.lists G (unifList q) S x`.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A dense island: `999 q ≤ 1000 |S| ≤ 1001 q`, and every site of `S` has at
most `q / 1000` non-neighbours in `S` besides itself. -/
def DenseBlock (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) (S : Finset W) : Prop :=
  999 * q ≤ 1000 * S.card ∧ 1000 * S.card ≤ 1001 * q ∧
    ∀ v ∈ S, 1000 * (S.card - 1 - (G.neighborFinset v ∩ S).card) ≤ q

/-- Pairwise disjoint blocks, each a singleton or a dense island. The blocks
need not cover all sites. -/
structure BlockPartition (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) where
  blocks : ℕ
  part : Fin blocks → Finset W
  disjoint : ∀ b b', b ≠ b' → Disjoint (part b) (part b')
  shape : ∀ b, (∃ v, part b = {v}) ∨ DenseBlock G q (part b)

/-- The block means: the conditional expectation of `f` given the exterior
of the block, under the uniform law on proper colourings. -/
noncomputable def blockMean {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}
    (P : BlockPartition G q) (f : (W → ℕ) → ℝ) :
    Fin P.blocks → ↥(Ω G (unifList q)) → ℝ :=
  fun b x => Order.project G (unifList q) (P.part b) f x

/-- The tree inequality on every residual instance of the block `S`. -/
def ResidualTreeBound (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) (S : Finset W) :
    Prop :=
  ∀ x ∈ Ω G (unifList q), TreeBound (Order.inside G S) (Order.lists G (unifList q) S x)

end Endpoint.External
