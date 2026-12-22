import Optimal.Base

/-! # Single-site resampling under a feasible pinning -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ : V → ℕ} {i : V}

/-- At any live site the heat bath preserves the uniform pinned measure. -/
lemma dom_finE_Pv (hi : i ∈ s) (f : (V → ℕ) → ℝ) :
    finE (pinned G (unifList q) s σ) (Pv G (unifList q) i f) =
      finE (pinned G (unifList q) s σ) f := by
  let X := fun x : V → ℕ => recolor x i 0
  refine Eq.trans ?_ (finE_given _ X f)
  refine finE_congr _ fun x hx => ?_
  have hxΩ := (mem_filter.mp hx).1
  have hxfix := (mem_filter.mp hx).2
  have hX : (pinned G (unifList q) s σ).filter (fun y => X y = X x) =
      pinned G (unifList q) {i} x := by
    ext y
    simp only [pinned, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hy, _⟩, he⟩
      refine ⟨hy, fun j hj => ?_⟩
      simpa [X, recolor, hj] using congrFun he j
    · rintro ⟨hy, he⟩
      refine ⟨⟨hy, fun j hj => ?_⟩, ?_⟩
      · exact (he j (by rintro rfl; contradiction)).trans (hxfix j hj)
      · funext j
        by_cases hj : j = i
        · simp [X, recolor, hj]
        · simpa [X, recolor, hj] using he j hj
  rw [given, hX]
  exact Pv_singleton (mem_filter.mpr ⟨hxΩ, fun _ _ => rfl⟩) f

end Optimal
