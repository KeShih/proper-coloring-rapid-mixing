import Endpoint.Walsh

/-! # Pair operators on the pinned coloring space -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (s : Finset V) (σ : V → ℕ)

abbrev B := orientationCubes G L s σ

def pair {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {s : Finset V}
    {σ : V → ℕ} (k : Walsh.Mode (B G L s σ)) : Finset ℕ :=
  {k.1.val.2.1, k.1.val.2.2}

/-- The minimum mass of a component marked by a mode. -/
def mass (w : V → ℝ) (k : Walsh.Mode (B G L s σ)) : ℝ :=
  (Walsh.trees (B G L s σ) k).inf' (Walsh.trees_nonempty (B G L s σ) k)
    (fun D => ∑ v ∈ D, w v)

/-- Contribution from a single unordered pair of colors. -/
def action (a : Walsh.Mode (B G L s σ) → ℝ) (f : ↥(pinned G L s σ) → ℝ)
    (p : Finset ℕ) (x : ↥(pinned G L s σ)) : ℝ :=
  ∑ k : Walsh.Mode (B G L s σ) with pair k = p,
    Walsh.rows (B G L s σ) k x * slow (Walsh.rows (B G L s σ)) a f k

end

end Endpoint.Palette
