import Endpoint.ErrScoreCutoffTreeCount
import Endpoint.ErrScoreCutoffTreeSum

/-! # Transferring the exceptional cutoff cost to the child mean -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

/-- Reversing the directed tree inversions charges both endpoints to
the same child law. This applies also when the report has zero mass. -/
theorem eventTree_cutoff (h : Record S V C t) (i : Free h) (e : Event V C)
    (H φ : (V → C) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ x ∈ ((A.endFrame d j h).next (j i.val) d e).space, 0 ≤ φ x)
    (hΔ : ∀ x ∈ ((A.endFrame d j h).next (j i.val) d e).space,
      ∀ y ∈ A.orderTrees d j (snoc h i e) x,
        (H y - H x)^2 ≤ K * (φ x + φ y) *
          ((A.orderForest d j t).k (snoc h i e) (Fin.last t) x y)^2 / (Fintype.card C : ℝ)^2) :
    A.eventTree d j h i e H ≤ 2 * K * finE ((A.endFrame d j h).next (j i.val) d e).space φ := by
  have he : ((A.endFrame d j h).next (j i.val) d e).space =
      A.childSpace d j (snoc h i e) := by
    rw [← endFrame_snoc]
    rfl
  rw [he] at hφ hΔ ⊢
  let p := snoc h i e
  refine symmetric_cutoff (A.childSpace d j p) (A.orderTrees d j p)
    ((A.orderForest d j t).k p (Fin.last t)) H φ hK hφ ?_ ?_
    ((A.orderForest d j t).k_nonneg p (Fin.last t))
    (A.order_tree_k_symm d j p (Fin.last t))
    (fun x _ => A.order_tree_k_sum d j p (Fin.last t) x) hΔ
  · exact fun _ _ _ hy => ((A.mem_orderTrees d j).mp hy).2.1
  · intro x y hy
    obtain ⟨hx, hy', hf⟩ := (A.mem_orderTrees d j).mp hy
    exact (A.mem_orderTrees d j).mpr ⟨hy', hx, hf.symm⟩

end Endpoint.History.Frame
