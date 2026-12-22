import Endpoint.LinkDefects
import ColoringFiveQuarters.Consequences

/-! # Colors that create a defective contact after one redraw -/

open Finset ColoringFiveQuarters

namespace Endpoint.PaletteFloor

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (q : ℕ) (l s : V) (x : V → ℕ)

/-- At most the old color and the colors available at the island endpoint
can fail to create a repeated neighbor color. -/
theorem defect_choices {r : ℝ} (hs : G.Adj l s) (hr : 4 ≤ r)
    (h : r < (availCard G (unifList q) x s : ℝ) ∧
      (availCard G (unifList q) x l : ℝ) ≤ r / 4) :
    (availCard G (unifList q) x s : ℝ) ≤
      2 * (((avail G (unifList q) x s).filter fun c =>
        s ∈ Link.defects (G.neighborFinset l) (range q) (recolor x s c)).card : ℝ) := by
  let A := avail G (unifList q) x s
  let B := avail G (unifList q) x l
  let D := A.filter fun c =>
    s ∈ Link.defects (G.neighborFinset l) (range q) (recolor x s c)
  have hsub : A ⊆ insert (x s) B ∪ D := by
    intro c hc
    by_cases he : c ∈ insert (x s) B
    · exact mem_union_left _ he
    have hn : ¬ ∀ v, G.Adj l v → x v ≠ c := fun H =>
      he (mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hc).1, H⟩))
    push Not at hn
    obtain ⟨v, hv, hvx⟩ := hn
    have hvs : v ≠ s := by
      rintro rfl
      exact he (mem_insert.mpr (.inl hvx.symm))
    refine mem_union_right _ (mem_filter.mpr ⟨hc, mem_filter.mpr
      ⟨(G.mem_neighborFinset ..).mpr hs, .inr ⟨v, (G.mem_neighborFinset ..).mpr hv, hvs, ?_⟩⟩⟩)
    simpa [recolor, hvs] using hvx
  have hc : (A.card : ℝ) ≤ B.card + 1 + (D.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_insert_le _ _) D.card))
  change r < (A.card : ℝ) ∧ (B.card : ℝ) ≤ r / 4 at h
  change (A.card : ℝ) ≤ 2 * (D.card : ℝ)
  linarith only [hr, h.1, h.2, hc]

end Endpoint.PaletteFloor
