import Endpoint.DoubleAction

/-! # Winning charges of marked endpoints -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ)
local notation "X" => {s // s ∈ Ω (support M) L}

/-- Squared currents winning at i on cubes whose other endpoint j uses the pair. -/
def winCharge (w : V → ℝ) (p : Finset ℕ) (i j : V) (f : X → ℝ) : ℝ :=
  ∑ k ∈ M.pairRows L σ p with
    i ∈ chooseMin w (M.trees L σ k) ∧ k.1.1.val.1 j ∈ p,
    (slow (M.rows L σ) (M.weight L σ w) f k)^2

end

end Endpoint.Multi
