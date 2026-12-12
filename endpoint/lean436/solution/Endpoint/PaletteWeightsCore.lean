import ColoringFiveQuarters.Defs

/-! # Bounds for an island boundary operator -/

open Finset
open scoped Classical
namespace Endpoint.PaletteFloor
noncomputable section

variable {I V : Type*}

/-- The comparison applies even to signed trial vectors. It gives the
sup-norm contraction and the relative estimate used in sensitivity. -/
structure IsAggregator (F : (V → ℝ) → (I → ℝ) → I → ℝ) (c : ℝ) : Prop where
  small : c ≤ 1 / 2
  nonneg : ∀ b u i, 0 ≤ F b u i
  upper : ∀ b u, (∀ v, b v ≤ 1) → (∀ i, u i ≤ 1) → ∀ i, F b u i ≤ c
  compare : ∀ b b' u u' (t d : ℝ), 0 ≤ t → 0 ≤ d →
    (∀ v, b v ≤ t * b' v) → (∀ i, u i ≤ t * u' i + d) →
    ∀ i, F b u i ≤ t * F b' u' i + d / 2

end
end Endpoint.PaletteFloor
