import Endpoint.HistoryCovSum
import Endpoint.OrderForestTrees
import Endpoint.HistorySpare

/-! # Marked score locality for the selected parent law -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open ReportLaw

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (good : Record S V C t → Prop)
  (H : A.Chosen d j good → Index V C → (V → C) → ℝ)

/-- The charge at the marked position covers every untested real slot of the parent. -/
theorem selectedScore_local
    (hlocal : ∀ w z x y, (∀ k, (A.endFrame d j w.val.1).graph.Adj (j w.val.2.val) k →
      tests z k = .any → x k = y k) → H w z x = H w z y)
    (p : {p : Record S V C (t+1) // A.marked d j p}) (x y : V → C)
    (he : ∀ k, 0 < A.charge j p.val (Fin.last t) k → x k = y k) :
    A.markedScore d j (A.selectedScore d j good H) p x =
      A.markedScore d j (A.selectedScore d j good H) p y := by
  rcases p with ⟨p,hp⟩
  obtain ⟨⟨h,i,e⟩,rfl⟩ := snocEquiv.surjective p
  change lastScore _ (snoc h i e) x = lastScore _ (snoc h i e) y
  rw [lastScore_snoc]
  unfold selectedScore
  split
  · rename_i hw
    cases e with
    | none => rfl
    | some z =>
      apply hlocal ⟨⟨h,i⟩,hw⟩ z x y
      intro k hadj ht
      have hf := A.cov_product_ne_zero d (schedule j h) h.2 hw.2.1.ne'
      have ha : A.graph.Adj (j i.val) k := ((A.finish_adj d hf _ _).mp hadj).1
      apply he
      change 0 < A.charge j (snoc h i (some z)) (Fin.last t) k
      rw [charge,schedule_snoc]
      simp [snoc,credit,ha,ht]
  · rfl

section Extension

variable (i : V) (G : Index V C → (V → C) → ℝ)

private def compatible (z : Index V C) (x : V → C) (σ : ↥A.space) : Prop :=
  A.likelihood i z σ.val ≠ 0 ∧ ∀ k, A.graph.Adj i k → tests z k = .any → σ.val k = x k

private def fromFiber (z : Index V C) (P : ↥A.space → Prop) : ℝ :=
  if h : ∃ σ, P σ then G z (outcome i d (some z) h.choose.val) else 0

/-- Read a score from a feasible parent with the specified untested slots.
An unobserved combination of slot values receives score zero. -/
def extendScore (z : Index V C) (x : V → C) : ℝ :=
  A.fromFiber d i G z (A.compatible i z x)

theorem extendScore_local (z : Index V C) (x y : V → C)
    (he : ∀ k, A.graph.Adj i k → tests z k = .any → x k = y k) :
    A.extendScore d i G z x = A.extendScore d i G z y := by
  apply congrArg (A.fromFiber d i G z)
  funext σ
  apply propext
  exact and_congr_right fun _ =>
    ⟨fun h k ha ht => (h k ha ht).trans (he k ha ht),
     fun h k ha ht => (h k ha ht).trans (he k ha ht).symm⟩

theorem extendScore_zero (z : Index V C) (hz : G z = 0) :
    A.extendScore d i G z = 0 := by
  funext x
  simp [extendScore,fromFiber,hz]

theorem extendScore_eq
    (hlocal : ∀ z (σ τ : ↥A.space), A.likelihood i z σ.val ≠ 0 →
      A.likelihood i z τ.val ≠ 0 →
      (∀ k, A.graph.Adj i k → tests z k = .any → σ.val k = τ.val k) →
      G z (outcome i d (some z) σ.val) = G z (outcome i d (some z) τ.val))
    (z : Index V C) (σ : ↥A.space) (hs : A.likelihood i z σ.val ≠ 0) :
    A.extendScore d i G z (outcome i d (some z) σ.val) =
      G z (outcome i d (some z) σ.val) := by
  have he : ∀ k, A.graph.Adj i k → tests z k = .any →
      σ.val k = outcome i d (some z) σ.val k := by
    intro k hk _
    simp [outcome,Erasure.project,recolor,hk.ne.symm]
  have hn : ∃ τ, A.compatible i z (outcome i d (some z) σ.val) τ := ⟨σ,hs,he⟩
  rw [extendScore,fromFiber,dif_pos hn]
  exact hlocal z hn.choose σ hn.choose_spec.1 hs fun k ha ht =>
    (hn.choose_spec.2 k ha ht).trans (he k ha ht).symm

end Extension
end Endpoint.History.Frame
end
