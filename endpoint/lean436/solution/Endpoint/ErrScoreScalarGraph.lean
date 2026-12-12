import Endpoint.ErrScoreScalarVar
import Endpoint.ErrScoreScalarForestBound
import Endpoint.ErrScoreScalarForestCount

/-! # A common center on an admissible parent graph -/

open Finset ColoringFiveQuarters
open scoped Classical
namespace Endpoint.History.Frame
open Masks
noncomputable section

variable {V C Y S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype Y] [Fintype S]
  (A : Frame V C) (i : V) {P : Parent ↥A.space Y} {L : P.Lift S}
  {b : Parent.Cutoff L} {χ : ↥A.space → ℝ} {r : ↥A.space → Y → ℝ}
  {c D C₀ : ℝ}

theorem clipped_variance
    (hL : TruePin.Admissible A.graph A.palette) (hne : A.space.Nonempty)
    (hμ : ∀ x, P.μ x = 1 / (Fintype.card ↥A.space : ℝ))
    (hloc : ∀ x y, A.scalarSlots i x y = 0 → P.clipped χ x = P.clipped χ y)
    (h : b.Comparison χ r A.scalarEdges (A.scalarSlots i) c D C₀ (Fintype.card C)) :
    P.centeredVar χ ≤ 2 * D^2 / c * b.U + (6 * C₀ / c^2) * avg P.μ P.dispersion :=
  h.variance hμ (fun _ he => A.scalarEdges_swap he) (A.scalarSlots_nonneg i)
    (fun x y => A.scalarSlots_symm i y x) (A.scalar_count i)
    (A.scalar_tree hL hne i P.μ hμ _ hloc)

/-- The scalar cost coefficient depends only on the regular mass,
the Lipschitz bounds and the dispersion coefficient. -/
theorem common_center
    (hL : TruePin.Admissible A.graph A.palette) (hne : A.space.Nonempty)
    (hμ : ∀ x, P.μ x = 1 / (Fintype.card ↥A.space : ℝ))
    (hloc : ∀ x y, A.scalarSlots i x y = 0 → P.clipped χ x = P.clipped χ y)
    (h : b.Comparison χ r A.scalarEdges (A.scalarSlots i) c D C₀ (Fintype.card C))
    (hd : P.d = avg P.μ (P.clipped χ))
    {J K : ℝ} (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hdisp : avg P.μ P.dispersion ≤ K * J) :
    P.scalarCost ≤ (2 + 6*D^2/c + (2 + 18*C₀/c^2)*K) * (J + b.U) := by
  have hc := h.positive
  have hC := h.constant
  have hv := A.clipped_variance i hL hne hμ hloc h
  refine (b.scalar_split χ h.covered hd).trans ?_
  have h1 : 0 ≤ 2 + 18*C₀/c^2 := by positivity
  have h2 : 0 ≤ 2 + 6*D^2/c := by positivity
  linear_combination 3*hv + mul_le_mul_of_nonneg_left hdisp h1 +
    mul_nonneg h2 hJ + mul_nonneg (mul_nonneg h1 hK) b.U_nonneg

end
end Endpoint.History.Frame
