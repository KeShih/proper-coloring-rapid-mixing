import Endpoint.ActualExploreBase
import Endpoint.FineApplicationData
import Endpoint.SweepFinalCore

/-! # Common geometric and exploration parameters

The broad-column and low-singleton costs depend only on the coarse
coefficients. Choose the fine tolerance, singleton degree threshold and
exploration cutoff in that order. Finally shrink the seed scale to meet
both the support bound and the four exploration estimates.

Only the reveal floor and the number of exceptional vertices depend on
the schedule. All the other constants are independent of the graph,
the test function and the requested accuracy.
-/

namespace Endpoint
open PaletteFloor External.Discovery
open External.JointSupport (wC)
noncomputable section
universe u

namespace ActualScales

def fiberCost (b : ℝ) := 8 / (Real.exp (-16 * (10 / b + 2)) / 16) ^ 3

theorem fiberCost_pos (b : ℝ) : 0 < fiberCost b := by
  unfold fiberCost
  positivity

def radius (MT MY MO η : ℝ) := max (max MY (MT / (η / 2))) (max MO 1)

def boundary (η t : ℝ) := (3 + 2 / η) * t ^ 2

def depth (ξ : ℝ) := Nat.log 2 ⌊1 / ξ⌋₊

end ActualScales

open ActualScales

/-- Absolute constants for the joint support law and its exploration. -/
structure ActualScales where
  C : ℝ
  b : ℝ
  K : ℝ
  κ : ℝ
  η : ℝ
  ζ : ℝ
  t : ℝ
  h : Coefficients C b K κ
  hη : 0 < η
  hη' : η ≤ fineMax b
  hηsmall : η ≤ 1 / 100000
  hz : 0 < ζ
  hz' : ζ ≤ 1 / 10
  ht : 0 < t
  ht' : t ≤ seedMax η
  u : ℝ
  MT : ℝ
  MY : ℝ
  MO : ℝ
  γ : ℝ
  ξ : ℝ
  hγ : 0 < γ
  hξ : 0 < ξ
  hξ' : ξ < 1
  tilt : 1 + Real.log 256 ≤ u
  transfer : 2 * (1 / sepScale b) * Real.exp (u + 1) * Real.exp 2 *
    (fiberCost b * momentB wC u + 1) ≤ MT
  island : Real.exp 2 * fiberCost b * momentB wC (u + (1 + 2 * MT)) ≤ MY
  quarter : γ ≤ 1 / 4
  reciprocal : γ ≤ 1 / (2 * MY)
  outside : 2 * (1 / sepScale b) / γ * Real.exp (u + MY + 1) ≤ MO
  fine : η * (MY + MO + 1) ≤ 1
  degree : ζ * (MO + MT / (η / 2) + 1) ≤ 1 / 2
  cutoff : boundary η t * radius MT MY MO η / ξ ≤ 1
  islandCost : fiberCost b * momentB wC (u + (1 + 2 * MT)) * boundary η t *
    radius MT MY MO η ≤ 1
  transferCost : 4 * (1 / sepScale b) * boundary η t * Real.exp (u + 1) / (η / 2) ≤ 1
  incidence : radius MT MY MO η *
    (2 * boundary η t + 2 * (depth ξ + 2) / 2 ^ depth ξ) ≤ 1 / 100

namespace ActualScales

theorem nonempty : Nonempty ActualScales := by
  obtain ⟨C, b, K, κ, h⟩ := coefficients_exist
  obtain ⟨u, MT, MY, MO, γ, hu, hMT, hMY, hγ, hquarter, hγY, hMO, η₀, hη₀, nextη⟩ :=
    order_consistent (fiberCost b) wC (1 / sepScale b) (fiberCost_pos b)
      (by unfold wC; norm_num) (one_div_pos.mpr (sepScale_pos h.base.threshold))
  let η := min η₀ (min (fineMax b) (1 / 100000))
  have hη : 0 < η := lt_min hη₀ (lt_min (fineMax_pos b) (by norm_num))
  obtain ⟨hηbound, ζ₀, hζ₀, nextζ⟩ := nextη η hη (min_le_left ..)
  let ζ := min ζ₀ (1 / 10)
  have hz : 0 < ζ := lt_min hζ₀ (by norm_num)
  obtain ⟨hzbound, nextQ⟩ := nextζ ζ hz (min_le_left ..)
  obtain ⟨ξ₀, hξ₀, nextξ⟩ := nextQ (radius MT MY MO η) le_rfl
  let ξ := min ξ₀ (1 / 2)
  have hξ : 0 < ξ := lt_min hξ₀ (by norm_num)
  have hξ' : ξ < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  obtain ⟨lam₀, hlam₀, nextLam⟩ := nextξ ξ hξ (min_le_left ..)
  let t := min (seedMax η) (Real.sqrt (lam₀ / (3 + 2 / η)))
  have ht : 0 < t := lt_min (seedMax_pos hη) (Real.sqrt_pos.mpr (by positivity))
  have hlam : boundary η t ≤ lam₀ := by
    have hsq := pow_le_pow_left₀ ht.le (show t ≤ Real.sqrt (lam₀ / (3 + 2 / η)) from
      min_le_right ..) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact (le_div_iff₀' (by positivity)).mp hsq
  obtain ⟨hcut, hi, htr, hinc⟩ := nextLam (boundary η t) (by unfold boundary; positivity) hlam
  exact ⟨⟨C, b, K, κ, η, ζ, t, h, hη, (min_le_right ..).trans (min_le_left ..),
    (min_le_right ..).trans (min_le_right ..), hz, min_le_right .., ht, min_le_left ..,
    u, MT, MY, MO, γ, ξ, hγ, hξ, hξ', hu, hMT, hMY, hquarter, hγY, hMO, hηbound,
    hzbound, hcut, hi, htr, hinc⟩⟩

variable (X : ActualScales) {a : ℝ} (s : ScheduleParams a X.ζ)

/-- The support constants are the same for every joint partition. -/
def constants : Constants where
  u := X.u
  MT := X.MT
  MY := X.MY
  MO := X.MO
  D0 := fiberCost X.b
  Crel := wC
  Clow := 1 / sepScale X.b
  CH := 1 / min (X.b * X.t ^ 2) (X.η / 8000000)
  k0 := s.k₀
  af := a

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {I : Finset V}
  (hI : Joint G q X.t X.η I) (hdeg : ∀ v, G.degree v + 2 ≤ q)

abbrev data :=
  hI.data hdeg X.ht X.hη (X.hη'.trans ((fineMax_le X.b).trans coarse_le))
    X.h.base.threshold (seedBound X.hη X.ht X.ht') X.ζ

def setup : ActualExplore.Setup G q where
  F := (X.data hI hdeg).F
  ζ := X.ζ
  γstar := X.γ
  ξ := X.ξ
  Q := radius X.MT X.MY X.MO X.η
  ζpos := X.hz
  ζle := X.hz'
  γpos := X.hγ
  γlt := lt_of_le_of_lt X.quarter (by norm_num)
  ξpos := X.hξ
  ξlt := X.hξ'
  Qge := le_max_of_le_right (le_max_right ..)

theorem scale (hq : supportMin X.b X.η X.t ≤ q) :
    External.JointSupport.Scale (X.data hI hdeg) :=
  hI.data_scale hdeg X.ht X.hη (X.hη'.trans ((fineMax_le X.b).trans coarse_le))
    X.h.base.threshold (seedBound X.hη X.ht X.ht') X.ζ X.hη' hq

theorem choice : Choice (X.setup hI hdeg).base (X.constants s) :=
  ⟨fiberCost_pos X.b, by change 0 ≤ wC; unfold wC; norm_num,
    one_div_pos.mpr (X.data hI hdeg).c_pos, one_div_pos.mpr (X.data hI hdeg).aMin_pos,
    s.a_pos, X.tilt, X.transfer, X.island, X.quarter, X.reciprocal, X.outside, X.fine,
    X.degree, le_rfl, X.cutoff, X.islandCost, X.transferCost, X.incidence,
    by simp [ActualExplore.Setup.base, ActualExplore.Setup.explorer]⟩

theorem terminal {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hp : ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ s : ScheduleParams a X.ζ, TerminalComparison.{u} s X.t X.η) :
    TerminalScales.{u} :=
  TerminalScales.of_small X.h X.hη X.hη' X.hz X.hz' X.ht X.ht' ha₀ fun _ ha hle =>
    ⟨ScheduleParams.choose ha X.hz, hp _ ha hle _⟩

end ActualScales
end
end Endpoint
