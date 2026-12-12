import Endpoint.HistoryCovMaskLocal

/-! # Locality of the disjoint pair comparison score -/

open Finset ColoringFiveQuarters
noncomputable section
namespace Endpoint

open ReportLaw Thinning JointReport

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
    [Fintype W] {s : Finset V} {ρ : ℝ}

namespace JointReport.Draw

variable (D : Draw s ρ W)

/-- The first mask selects the reported index. The second compares its
conditional mean to the means of reports on disjoint slots. -/
def pairH (x : V → Option C) (r : Finset V) (e : Index V C → ℝ) (z : Index V C) : ℝ :=
  Masks.avg D.μ fun w => (D.U x r w 0 z / mass s x z) *
    (∑ y, (D.U x r w 1 y / Fintype.card C) * (e y - e z))

theorem pairH_pass_local (r : Finset V) {x x' : V → Option C} (e : Index V C → ℝ)
    (hd : ∀ w, D.μ w ≠ 0 → Disjoint (D.R w 0) (D.R w 1)) (z : Index V C)
    (hx : ∀ v, (tests z v).check (x v) = true)
    (hx' : ∀ v, (tests z v).check (x' v) = true)
    (he : ∀ v, tests z v = .any → x v = x' v) :
    D.pairH x r e z = D.pairH x' r e z := by
  unfold pairH Masks.avg
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : D.μ w = 0
  · simp [hw]
  dsimp only
  have hr : D.U x r w 0 z / mass s x z = D.U x' r w 0 z / mass s x' z :=
    (restricted_ratios s ρ x r (D.R w 0) z hx).1.trans
      (restricted_ratios s ρ x' r (D.R w 0) z hx').1.symm
  rw [hr]
  by_cases hu : restrictedWeight s ρ r (D.R w 0) z = 0
  · simp [U,restrictedMass,hu]
  have hag : ∀ v ∈ D.R w 1, x v = x' v :=
    fun v hv => he v (restrictedWeight_any hu (disjoint_left.mp (hd w hw).symm hv))
  rw [D.U_eq_of_agree r w 1 hag]

end JointReport.Draw

namespace History.Frame

variable (A : Frame V C) (d : C) (i : V)

theorem pair_slots_outcome (z : Index V C) (σ : V → C) :
    slots (A.memo i) A.graph i (outcome i d (some z) σ) =
      slots (A.memo i) A.graph i σ := by
  funext k
  by_cases ha : A.graph.Adj i k
  · simp [slots,ha,outcome,Erasure.project,recolor,ha.ne.symm]
  simp [slots,ha]

theorem pairH_local (D : Draw (A.original i) ρ W) (e : Index V C → ℝ)
    (hd : ∀ w, D.μ w ≠ 0 → Disjoint (D.R w 0) (D.R w 1))
    (z : Index V C) (σ τ : ↥A.space)
    (hs : A.likelihood i z σ.val ≠ 0) (ht : A.likelihood i z τ.val ≠ 0)
    (he : ∀ k, A.graph.Adj i k → tests z k = .any → σ.val k = τ.val k) :
    D.pairH (slots (A.memo i) A.graph i (outcome i d (some z) σ.val))
        (A.graph.neighborFinset i) e z =
      D.pairH (slots (A.memo i) A.graph i (outcome i d (some z) τ.val))
        (A.graph.neighborFinset i) e z := by
  rw [A.pair_slots_outcome d i z σ.val, A.pair_slots_outcome d i z τ.val]
  have pass (a : V → C) (h : A.likelihood i z a ≠ 0) :
      ∀ k, (tests z k).check (slots (A.memo i) A.graph i a k) = true := by
    by_contra hn
    apply h
    rw [likelihood,chance_eq,ReportLaw.mass,if_neg hn,zero_div]
  refine D.pairH_pass_local _ e hd z (pass _ hs) (pass _ ht) ?_
  intro k hk
  by_cases ha : A.graph.Adj i k
  · simp [slots,ha,he k ha hk]
  simp [slots,ha]

end History.Frame
end Endpoint
end
