import Endpoint.ErrScoreScalarForestDefs
import Endpoint.ScoreSlots

/-! # Counting changed slots from a fixed parent coloring -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (A : Frame V C)

/-- The possible endpoints, keeping the starting coloring fixed. -/
def scalarOutgoing (x : ↥A.space) : Finset (V → C) :=
  (A.scalarEdges.filter (fun e => e.1 = x)).image (fun e => e.2.val)

lemma scalar_outgoing (x : ↥A.space) :
    ScoreSlots.Outgoing A.graph A.palette univ x.val x.val (A.scalarOutgoing x) := by
  have hp (z : ↥A.space) : z.val ∈ pinned A.graph A.palette univ x.val :=
    mem_filter.mpr ⟨z.property, fun v hv => (hv (mem_univ v)).elim⟩
  refine ⟨hp x, ?_, ?_⟩
  · intro z hz
    obtain ⟨e, _, rfl⟩ := mem_image.mp hz
    exact hp e.2
  · intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hz
    obtain ⟨hflip, hstart⟩ := mem_filter.mp he
    rw [← hstart]
    exact A.mem_scalarEdges.mp hflip

lemma scalar_sum (x : ↥A.space) (f : (V → C) → ℝ) :
    ∑ e ∈ A.scalarEdges, (if e.1 = x then f e.2.val else 0) =
      ∑ z ∈ A.scalarOutgoing x, f z := by
  unfold scalarOutgoing
  rw [← sum_filter, sum_image]
  intro e he e' he' hz
  exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) (Subtype.ext hz)

/-- Each changed neighbor and its new color specify at most one inversion. -/
theorem scalar_count (i : V) (x : ↥A.space) :
    ∑ e ∈ A.scalarEdges, (if e.1 = x then A.scalarSlots i e.1 e.2 else 0) ≤
      (Fintype.card C : ℝ)^2 := by
  have hs := (card_le_card (A.sub i)).trans (A.slack i).le
  refine le_trans ?_ ((A.scalar_outgoing x).total_count _ hs)
  rw [← A.scalar_sum x (fun z => ((changed (A.graph.neighborFinset i) x.val z).card : ℝ))]
  apply le_of_eq
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.1 = x <;> simp [h, scalarSlots]

end Endpoint.History.Frame
end
