import Endpoint.SeparateInputs
import Endpoint.SweepBadCore

/-! # Uniform terminal comparisons at the support scales

The geometric constants and the reveal schedule are fixed before either
accuracy exponent. The sweep estimate then supplies every precision of
the neighbourhood multiplicity bound on those same partitions.
-/

namespace Endpoint
open PaletteFloor

universe u

/-- Choose the geometry before the reveal threshold. The terminal comparison
itself selects its power before it sees the graph or the test function. -/
def TerminalScales : Prop :=
  ∃ C b K κ η ζ t : ℝ, Coefficients C b K κ ∧
    0 < η ∧ η ≤ fineMax b ∧ 0 < ζ ∧ ζ ≤ 1/10 ∧ 0 < t ∧ t ≤ seedMax η ∧
    ∀ α : ℝ, 0 < α → ∃ a : ℝ, 2000 * a ≤ α ∧
      ∃ s : ScheduleParams a ζ, TerminalComparison.{u} s t η

/-- A comparison for every sufficiently small positive reveal threshold
suffices. The cutoff can depend on all the geometry. -/
theorem TerminalScales.of_small {C b K κ η ζ t a₀ : ℝ}
    (h : Coefficients C b K κ) (hη : 0 < η) (hη' : η ≤ fineMax b)
    (hz : 0 < ζ) (hz' : ζ ≤ 1/10) (ht : 0 < t) (ht' : t ≤ seedMax η)
    (ha₀ : 0 < a₀)
    (hp : ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ s : ScheduleParams a ζ, TerminalComparison.{u} s t η) :
    TerminalScales.{u} := by
  refine ⟨C,b,K,κ,η,ζ,t,h,hη,hη',hz,hz',ht,ht',?_⟩
  intro α hα
  let a := min a₀ (α / 2000)
  have ha : 0 < a := lt_min ha₀ (by positivity)
  exact ⟨a, (le_div_iff₀' (by norm_num : (0 : ℝ) < 2000)).mp (min_le_right ..),
    hp a ha (min_le_left ..)⟩

theorem endpoint_of_sweep (hbad : Sweep.BadEstimate.{u}) (hterm : TerminalScales.{u}) :
    Statement.{u} := by
  obtain ⟨C,b,K,κ,η,ζ,t,h,hη,hη',_,hz,ht,ht',hp⟩ := hterm
  refine endpoint_of_terminal_comparison hη (hη'.trans (fineMax_le b))
    ht (ht'.trans (seedMax_le η)) hz ?_ hp
  exact fun _ ha => Sweep.crowded_of_badmass hbad h hη hη' ht ht' hz ha

end Endpoint
