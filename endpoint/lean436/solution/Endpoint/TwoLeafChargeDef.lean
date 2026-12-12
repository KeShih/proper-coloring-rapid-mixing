import Endpoint.LeafEnergySpectrum

/-! # Charge of a site for winning components of a fixed pair -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Palette.TwoLeaf

noncomputable def assigned {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)
    (i : V) (p : Finset ℕ) (w : V → ℝ) (f : ↥(pinned G L s σ) → ℝ) : ℝ :=
  ∑ k ∈ modes G L s σ T e with pair k = p ∧ i ∈ chooseMin w (Walsh.trees (B G L s σ) k),
    (slow (Walsh.rows (B G L s σ)) (mass G L s σ w) f k)^2

end Endpoint.Palette.TwoLeaf
