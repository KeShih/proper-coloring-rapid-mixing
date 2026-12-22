import Endpoint.TwoLeafGraph
import Endpoint.LeafEnergyOperator

/-! # Pair operators on the two children of a two-color leaf -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open Endpoint.Palette.LeafEnergy

namespace Endpoint.Palette.TwoLeaf

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)
  (v : V) (c : ℕ) (i : V) (γ : ℕ)

local notation "H" => G.deleteIncidenceSet v
local notation "s₀" => (s.erase v)
local notation "σ₀" => (Function.update σ v c)
local notation "Y" => {y // y ∈ child G L s σ T e v c}

/-- The difference between the pinned and unpinned pair currents. -/
def delta (w : V → ℝ) (f : ↥(pinned H L s₀ σ₀) → ℝ)
    (g : ↥(pinned H (pinList L i γ) s₀ σ₀) → ℝ) (p : Finset ℕ) (y : Y) : ℝ :=
  if hy : y ∈ doubles G L s σ T e v c i γ then
    action H (pinList L i γ) s₀ σ₀ (mass H (pinList L i γ) s₀ σ₀ w) g p
      ((pinEquiv G L s σ T e v c i γ).symm ⟨y,hy⟩).val -
      action H L s₀ σ₀ (mass H L s₀ σ₀ w) f p y.val
  else 0

end
end Endpoint.Palette.TwoLeaf
