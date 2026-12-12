import Endpoint.TreeBudgetRaw

/-! # Conditional expectation of the raw tree charge -/

namespace Endpoint.JointReport.Draw
open Finset ReportLaw Masks ScoreDiff
open scoped Classical
noncomputable section

variable {V C W X T : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] [Fintype X] {s : Finset V} {ρ : ℝ}
  (D : Draw s ρ W) (x : X → V → Option C) (r : Finset V) (y : Index V C)
  (g : Index V C → ℝ) (n : ℕ) (M : Moves X T) (a : V → Option C)

/-- With the restricted ratio fixed on the child, the raw charge can
be integrated by first choosing a child and then a joint mask. -/
theorem charge_eq_raw
    (h : ∀ i w j, D.U (x i) r w j y / mass s (x i) y = D.U a r w j y / mass s a y) :
    D.charge x r y g n M a = M.law.mean (fun i => D.rawCharge (x i) r g n y) := by
  have hm (i : X) (w : W × Fin n) : D.mix r y (x i) n w = D.mix r y a n w :=
    congrArg (D.μ w.1 * ·) (h i w.1 w.2)
  unfold rawCharge
  simp_rw [hm]
  exact avg_swap (D.mix r y a n) M.law.prob
    (fun w i => avg (D.M (x i) w.1) (fun z => g z ^ 2))

end
end Endpoint.JointReport.Draw
