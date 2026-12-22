import Endpoint.PaletteWeightsSensitivity
import Endpoint.PaletteWeightsGraphRow
import Endpoint.PaletteWeightsPhi

/-! # Boundary weights from available colors in a graph -/

open Finset ColoringFiveQuarters
namespace Endpoint.PaletteFloor
noncomputable section

variable {V C I : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] [Fintype I]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
  (Y : I → Finset V) (S : Finset V) (κ r : ℝ)

/-- The threshold on singleton sites is `r = B * χ * q`. -/
def siteWeight (x : V → C) (v : V) : ℝ :=
  attenuate ((availCard G (fun _ => P) x v : ℝ) - r)

def islandExcess (x : V → C) (i : I) : ℝ :=
  islandMean G P (Y i) x - κ * width G Y P.card i

def commonWeight (x : V → C) : I → ℝ :=
  islandVector (aggregate G Y S P.card κ) (siteWeight G P r x) (islandExcess G P Y κ x)

def rho (x : V → C) : I → ℝ :=
  aggregate G Y S P.card κ (siteWeight G P r x) (commonWeight G P Y S κ r x)

def omega (x : V → C) : V → ℝ :=
  parentWeight Y S (siteWeight G P r x) (commonWeight G P Y S κ r x)

def incomingMass (x : V → C) : I → V → ℝ :=
  incoming G Y S P.card (siteWeight G P r x) (commonWeight G P Y S κ r x)

omit [DecidableEq V] in
theorem site_sensitivity (x y : V → C) (v : V) :
    siteWeight G P r x v ≤ Real.exp (changedCount x y) * siteWeight G P r y v := by
  refine (attenuate_change _ ((availCard G (fun _ => P) y v : ℝ) - r)).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (availCard_change G P x y v))
    (attenuate_pos _).le

theorem excess_change (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hq : 0 < P.card) (hdeg : ∀ v, G.degree v ≤ P.card) (x y : V → C) :
    ∑ i, |islandExcess G P Y κ x i - islandExcess G P Y κ y i| ≤ changedCount x y := by
  simp only [islandExcess, sub_sub_sub_cancel_right]
  exact sum_islandMean_change G P Y hY hq hdeg x y

variable {G P Y S κ} {c : ℝ} (h : IsAggregator (aggregate G Y S P.card κ) c)
include h

theorem common_value (x : V → C) (i : I) :
    commonWeight G P Y S κ r x i =
      attenuate (islandExcess G P Y κ x i) * rho G P Y S κ r x i :=
  h.value _ _ _

theorem rho_nonneg (x : V → C) (i : I) : 0 ≤ rho G P Y S κ r x i :=
  h.nonneg _ _ _

theorem rho_bound (x : V → C) (i : I) : rho G P Y S κ r x i ≤ c :=
  h.rho_le (islandExcess G P Y κ x) (fun _ => attenuate_le _) i

variable (hY : Pairwise fun i j => Disjoint (Y i) (Y j))
    (hq : 0 < P.card) (hdeg : ∀ v, G.degree v ≤ P.card)
include hY hq hdeg

theorem common_sensitivity (x y : V → C) (i : I) :
    commonWeight G P Y S κ r x i ≤ Real.exp (3 * changedCount x y) *
      commonWeight G P Y S κ r y i :=
  h.sensitivity (fun _ => (attenuate_pos _).le) (site_sensitivity G P r x y)
    (excess_change G P Y κ hY hq hdeg x y) i

theorem rho_change (x y : V → C) (i : I) :
    rho G P Y S κ r x i ≤ Real.exp (3 * changedCount x y) * rho G P Y S κ r y i :=
  h.rho_sensitivity (fun _ => (attenuate_pos _).le) (fun _ => (attenuate_pos _).le)
    (site_sensitivity G P r x y) (excess_change G P Y κ hY hq hdeg x y) i

omit [DecidableEq V] [Fintype I] h hY hq hdeg in
private theorem site_three (x y : V → C) (v : V) :
    siteWeight G P r x v ≤ Real.exp (3 * changedCount x y) * siteWeight G P r y v :=
  (site_sensitivity G P r x y v).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [changedCount_nonneg x y])) (attenuate_pos _).le)

theorem omega_change (x y : V → C) (v : V) :
    omega G P Y S κ r x v ≤ Real.exp (3 * changedCount x y) * omega G P Y S κ r y v :=
  parentWeight_compare Y S (site_three (G := G) (P := P) r x y)
    (common_sensitivity r h hY hq hdeg x y) v

theorem incoming_change (x y : V → C) (i : I) (l : V) :
    incomingMass G P Y S κ r x i l ≤ Real.exp (3 * changedCount x y) *
      incomingMass G P Y S κ r y i l :=
  incoming_compare G Y S (by exact_mod_cast hq : (0 : ℝ) < P.card)
    (site_three (G := G) (P := P) r x y) (common_sensitivity r h hY hq hdeg x y) i l

end
end Endpoint.PaletteFloor
