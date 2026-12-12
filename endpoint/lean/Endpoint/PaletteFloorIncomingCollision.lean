import Endpoint.PaletteFloorIncomingCollisionSum
import Endpoint.PaletteFloorNormalization

/-! # The incoming collision estimate under the original coloring law -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.PaletteFloor.Collision

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

local notation "L" => (unifList q : V → Finset ℕ)
local notation "X" => (Ω G L)

variable (v : V) (f m : (V → ℕ) → ℝ) (T : (V → ℕ) → Finset V)

local notation "N" => (G.neighborFinset v)


/-- The contact set may depend on the entire coloring. -/
theorem estimate (hdeg : ∀ i, G.degree i + 2 ≤ q) (hm : ∀ x ∈ X, 0 ≤ m x ∧ m x ≤ 1)
    (hs : ∀ x ∈ X, ∀ y ∈ X, (univ.filter fun i : V => x i ≠ y i).card ≤ 2 →
      m x ≤ Real.exp 6 * m y)
    (hT : ∀ x ∈ X, T x ⊆ N)
    {J : ℝ} (hJ : 0 ≤ J)
    (ho : ∀ x ∈ X, ∀ l ∈ T x, (availCard G L x l : ℝ) ≤
      4 * ((avail G L x v ∩ avail G L x l).card : ℝ))
    (ha : ∀ x ∈ X, ∀ l ∈ T x, 1 + ((G.neighborFinset l ∩ T x).card : ℝ) ≤
      J * availCard G L x l) :
    meanSquare G q f (fun x => m x * (T x).card) ≤
      (32 * (1 + J) + 4 * Real.exp 6) *
        meanSquare G q f (fun x => m x * availCard G L x v) +
      24 * q * ∑ l ∈ N, finNormSq X (Qv G L l f) := by
  unfold meanSquare finNormSq finInner finE
  simp only [← sq, ← sum_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right
    (total G q v f m T (by have := hdeg v; omega) hm hs hT hJ ho ha) (Nat.cast_nonneg _)

end
end Endpoint.PaletteFloor.Collision
