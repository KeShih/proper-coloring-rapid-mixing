import Endpoint.PaletteWeightsApplication
import Endpoint.PaletteWeightsGraphTotal

/-! # The fixed point and sensitivity bounds on a graph -/

open Finset ColoringFiveQuarters
namespace Endpoint.PaletteFloor
noncomputable section

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
  (Y : I → Finset V) (S : Finset V) (κ r : ℝ)

def rhoStep (x : V → C) (z : I → ℝ) : I → ℝ :=
  aggregate G Y S P.card κ (siteWeight G P r x)
    (fun i => attenuate (islandExcess G P Y κ x i) * z i)

variable {κ η : ℝ} (hq : 0 < P.card) (hκ : 0 < κ) (hη : 0 ≤ η)
    (hc : 244 * κ * η ≤ 1 / 2)
    (hY : Pairwise fun i j => Disjoint (Y i) (Y j)) (hS : ∀ i, Disjoint S (Y i))
    (hrow : ∀ i, ∀ l ∈ Y i, ((G.neighborFinset l \ Y i).card : ℝ) ≤ η * P.card)

include hq hκ hη hc hY hS hrow

/-- The graph operator has the unique solution used in the paper.
The equation also applies to empty islands and to an empty index type. -/
theorem rho_fixed (x : V → C) :
    Function.IsFixedPt (rhoStep G P Y S κ r x) (rho G P Y S κ r x) ∧
    (∀ z, Function.IsFixedPt (rhoStep G P Y S κ r x) z → z = rho G P Y S κ r x) ∧
    (∀ i, 0 ≤ rho G P Y S κ r x i ∧ rho G P Y S κ r x i ≤ 244 * κ * η) := by
  have h := aggregate_isAggregator G Y S (by exact_mod_cast hq) hκ hη hc hY hS hrow
  refine ⟨?_, ?_, fun i => ⟨rho_nonneg r h x i, rho_bound r h x i⟩⟩
  · change rhoStep G P Y S κ r x (rho G P Y S κ r x) = _
    unfold rhoStep
    rw [← funext (common_value r h x)]
    rfl
  · intro z hz
    let u := fun i => attenuate (islandExcess G P Y κ x i) * z i
    have hu : Function.IsFixedPt (weightedStep (aggregate G Y S P.card κ)
        (siteWeight G P r x) (islandExcess G P Y κ x)) u := by
      funext i
      exact congrArg (attenuate (islandExcess G P Y κ x i) * ·) (congrFun hz i)
    have he : u = commonWeight G P Y S κ r x := h.unique hu
    exact Eq.trans (Eq.symm hz) (congrArg (aggregate G Y S P.card κ (siteWeight G P r x)) he)

/-- For assignments at Hamming distance j all three weight functions
change by at most a multiplicative factor exp(3 j). -/
theorem weights_sensitivity (hdeg : ∀ v, G.degree v ≤ P.card) (x y : V → C) :
    (∀ v, omega G P Y S κ r x v ≤ Real.exp (3 * changedCount x y) * omega G P Y S κ r y v) ∧
    (∀ i l, incomingMass G P Y S κ r x i l ≤ Real.exp (3 * changedCount x y) *
      incomingMass G P Y S κ r y i l) ∧
    (∀ i, rho G P Y S κ r x i ≤ Real.exp (3 * changedCount x y) * rho G P Y S κ r y i) := by
  have h := aggregate_isAggregator G Y S (by exact_mod_cast hq) hκ hη hc hY hS hrow
  exact ⟨omega_change r h hY hq hdeg x y, incoming_change r h hY hq hdeg x y,
    rho_change r h hY hq hdeg x y⟩

/-- Heavy users at a low-palette island consume at most a quarter of
its outgoing edge mass. -/
theorem low_incoming_quarter (x : V → C) {i : I} {H : Finset V}
    (hi : 1 ≤ κ * width G Y P.card i)
    (ha : islandMean G P (Y i) x ≤ κ * width G Y P.card i)
    (hH : H ⊆ Y i) (hn : (H.card : ℝ) ≤ 51 * κ * width G Y P.card i) :
    ∑ l ∈ H, incomingMass G P Y S κ r x i l ≤
      width G Y P.card i * commonWeight G P Y S κ r x i / 4 := by
  have h := aggregate_isAggregator G Y S (by exact_mod_cast hq) hκ hη hc hY hS hrow
  have hφ : attenuate (islandExcess G P Y κ x i) = 1 := by
    simp only [attenuate, islandExcess, max_eq_right (sub_nonpos.mpr ha), neg_zero, Real.exp_zero]
  rw [common_value r h x i, hφ, one_mul]
  exact incoming_heavy_quarter G Y S (siteWeight G P r x)
    (commonWeight G P Y S κ r x) hi hH hn

end
end Endpoint.PaletteFloor
