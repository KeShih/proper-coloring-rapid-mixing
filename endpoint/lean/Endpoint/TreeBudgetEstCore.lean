import Endpoint.TreeBudgetMoves
import Endpoint.HistoryCovMaskLocal
import Endpoint.ScoreSlotsPair

/-! # Reading only untested slots in the tree comparison -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
noncomputable section

namespace Endpoint

open ReportLaw JointReport ScoreSlots

namespace JointReport.Draw

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ} (D : Draw s ρ W)
  {n : ℕ} {r : Finset V} {z : Index V C} {a : V → Option C} {w : W × Fin n}

theorem mix_untested (hw : D.mix r z a n w ≠ 0) {R : Finset V}
    (hR : Disjoint R (D.R w.1 w.2)) (v : V) (hv : v ∈ R) : tests z v = .any := by
  have hn : Thinning.restrictedWeight s ρ r (D.R w.1 w.2) z ≠ 0 := by
    intro he
    exact hw (by simp [mix,U,Thinning.restrictedMass,he])
  exact Thinning.restrictedWeight_any hn (disjoint_left.mp hR hv)

theorem mix_positive (hw : D.mix r z a n w ≠ 0) : D.μ w.1 ≠ 0 :=
  fun h => hw (by simp [mix, h])

/-- The full mask reads no color outside Q. Treat the excluded real
slots as fixed virtual assignments when applying the variation bound. -/
theorem full_restrict (v : V → Option C) (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (w : W) (x : V → C) :
    D.M (slots v G i x) w =
      raw s (D.Q w) (D.Q w ∩ G.neighborFinset i) v x := by
  apply D.M_eq_of_agree
  intro j hj
  simp [slots,readSlots,hj]

end JointReport.Draw

namespace History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (h : Record S V C t) (i : Free h) (z : Index V C)

local notation "r" => (SimpleGraph.neighborFinset (Frame.graph (endFrame A d j h)) (j i.val))
local notation "k" => (snoc h i (some z))

/-- Every changed slot read by a disjoint mask has unit charge at the
last position. The set of original neighbors may be larger. -/
theorem changed_read_le (hmass : 0 < A.mass d (schedule j h) h.2)
    (he : (A.endFrame d j h).eventMass (j i.val) (some z) ≠ 0)
    (Q : Finset V) (hq : ∀ v ∈ Q, tests z v = .any)
    (x y : V → C) :
    ((changed (Q ∩ r) x y).card : ℝ) ≤
      (A.orderForest d j t).k k (Fin.last t) x y := by
  let p := (A.orderForest d j t).charge k (Fin.last t)
  change _ ≤ ∑ v ∈ changed univ x y, p v
  have hf := A.cov_product_ne_zero d (schedule j h) h.2 hmass.ne'
  have hk : 0 < A.mass d (schedule j k) (k).2 := by
    rw [mass_snoc]
    exact mul_pos hmass (lt_of_le_of_ne (finE_nonneg _ fun σ _ =>
      (A.endFrame d j h).prob_nonneg _ _ σ) he.symm)
  calc
    _ = ∑ v ∈ changed (Q ∩ r) x y, p v := by
      rw [← show (∑ _v ∈ changed (Q ∩ r) x y, (1 : ℝ)) =
        (changed (Q ∩ r) x y).card by simp]
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨hqv,hrv⟩ := mem_inter.mp (mem_filter.mp hv).1
      have hag := ((A.finish_adj d hf _ _).mp ((SimpleGraph.mem_neighborFinset ..).mp hrv)).1
      simp only [p, orderForest, if_pos hk]
      rw [charge,schedule_snoc]
      simp [snoc,credit,hag,hq v hqv]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ =>
        (A.orderForest d j t).nonneg _ _ _
      exact fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩

theorem child_outgoing {m : ℕ} (u : Record S V C m) (x : ↥(A.childSpace d j u)) :
    let a := A.finish d (schedule j u) u.2
    Outgoing a.graph a.palette univ x.val x.val (A.orderTrees d j u x.val) := by
  have aux {y : V → C} (hy : y ∈ A.childSpace d j u) :
      y ∈ pinned (A.finish d (schedule j u) u.2).graph
        (A.finish d (schedule j u) u.2).palette univ x.val :=
    mem_filter.mpr ⟨hy, fun v hv => (hv (mem_univ v)).elim⟩
  exact ⟨aux x.property, fun y hy => aux ((A.mem_orderTrees d j).mp hy).2.1,
    fun y hy => ((A.mem_orderTrees d j).mp hy).2.2⟩

end History.Frame
end Endpoint
