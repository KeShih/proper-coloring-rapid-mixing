import Endpoint.JointReportDraw

/-! # Symmetry of the disjoint pair of restricted masks -/

open Finset

namespace Endpoint.JointReport

variable {V : Type*} [Fintype V] [DecidableEq V] {ρ : ℝ}

/-- Exchanging the two equally weighted tags in every coordinate preserves
the probability of the whole assignment and exchanges the two masks. -/
theorem categorical_swap (s : Finset V) (hρ : 0 ≤ ρ) (hs : 9 * ρ ≤ 1/8)
    (f : Finset V → Finset V → ℝ) :
    let D := categorical s hρ hs
    Masks.avg D.μ (fun r => f (D.R r 0) (D.R r 1)) =
      Masks.avg D.μ (fun r => f (D.R r 1) (D.R r 0)) := by
  let e := Equiv.swap (tag 0) (tag 1)
  have wt (t : Tag) : tagProb ρ (e t) = tagProb ρ t := by
    by_cases h : t = tag 0
    · rw [h, show e (tag 0) = tag 1 by simp [e]]
      rfl
    by_cases k : t = tag 1
    · rw [k, show e (tag 1) = tag 0 by simp [e]]
      rfl
    rw [Equiv.swap_apply_of_ne_of_ne h k]
  let swap : (V → Tag) → V → Tag := fun r i => e (r i)
  have inv : Function.Involutive swap := by
    intro r
    funext i
    simp [swap, e]
  have hm (r : V → Tag) (t u : Tag) (h : e u = t) :
      mask s t (swap r) = mask s u r := by
    ext i
    simp only [mask, mem_filter, swap, ← h, e.injective.eq_iff]
  dsimp only [categorical, Masks.avg]
  refine Fintype.sum_bijective swap inv.bijective _ _ ?_
  intro r
  rw [hm r (tag 1) (tag 0) (by simp [e]), hm r (tag 0) (tag 1) (by simp [e])]
  simp only [swap, wt]

end Endpoint.JointReport
