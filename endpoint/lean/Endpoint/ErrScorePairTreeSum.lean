import Endpoint.ErrScorePairDraw

/-! # Summing the comparison cost over the first report -/

open Finset
noncomputable section
namespace Endpoint.JointReport.Draw
open ReportLaw Masks

variable {V C W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype W] {s : Finset V} {ρ : ℝ} (D : Draw s ρ W)
    (x : V → Option C) (r : Finset V) (a : ℝ)

def pairPrice (e : Index V C → ℝ) (z : Index V C) : ℝ :=
  avg (fun w => D.μ w * (D.U x r w 0 z / mass s x z))
    (fun w => avg (D.U x r w 1) (fun y => (e y - e z) ^ 2) / (Fintype.card C : ℝ))

theorem pairPrice_row (hρ : 0 < ρ) (hρ' : ρ < 1) (ha : 0 < a)
    (e : Index V C → ℝ) (z : Index V C) :
    mass s x z / a * D.pairPrice x r e z =
      ∑ y, D.pairK x r a z y * (e z - e y) ^ 2 := by
  simp only [pairPrice, pairK, avg, mul_sum, sum_div, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
  by_cases hz : mass s x z = 0
  · simp [hz, D.U_mass_support x r hρ hρ' w 0 z hz]
  · rw [sub_sq_comm (e y) (e z)]
    field_simp

theorem pairPrice_sum (hρ : 0 < ρ) (hρ' : ρ < 1) (ha : 0 < a)
    (e : Index V C → ℝ) :
    avg (fun z => mass s x z / a) (D.pairPrice x r e) = compareCost (D.pairK x r a) e :=
  sum_congr rfl fun z _ => D.pairPrice_row x r a hρ hρ' ha e z

end Endpoint.JointReport.Draw
end
