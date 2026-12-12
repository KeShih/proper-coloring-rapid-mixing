import Endpoint.HistoryMean
import Endpoint.OrderMarked

/-! # The observation posterior equals the successive center means

Test the two unnormalized branch identities at a single residual
assignment. This also handles histories that contain skipped centers.
-/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)

lemma emission_fiber (h : Record S V C t) (f : (V → C) → ℝ)
    {x : V → C} (hx : x ∈ A.childSpace d j h) :
    (∑ σ ∈ A.space, A.emission d j h.1 σ (h.2,x) * f σ) =
      A.product d (schedule j h) h.2 * A.mean d (schedule j h) h.2 f x := by
  let g := fun y : V → C => if y = x then (1 : ℝ) else 0
  calc
    _ = ∑ σ ∈ A.space, A.path d (schedule j h) h.2 σ *
        (f σ * g (project d (schedule j h) h.2 σ)) := by
      refine sum_congr rfl fun σ _ => ?_
      change (A.path d (schedule j h) h.2 σ *
        g (project d (schedule j h) h.2 σ)) * f σ = _
      ring
    _ = _ := by
      rw [A.branch_mean]
      change x ∈ (A.finish d (schedule j h) h.2).space at hx
      simp [g, hx]

lemma emission_card (h : Record S V C t)
    {x : V → C} (hx : x ∈ A.childSpace d j h) :
    (∑ σ ∈ A.space, A.emission d j h.1 σ (h.2,x)) =
      A.product d (schedule j h) h.2 := by
  have he := A.branch d (schedule j h) h.2 (fun y => if y = x then (1 : ℝ) else 0)
  change x ∈ (A.finish d (schedule j h) h.2).space at hx
  simp only [sum_ite_eq', if_pos hx, mul_one] at he
  exact he

variable [DecidableEq S]

/-- The posterior used by the order comparison is the iterated update
on every positive branch, regardless of whether the trace is marked. -/
theorem markedChannel_F (h : Record S V C (t+1)) (f : (V → C) → ℝ)
    (hp : A.mass d (schedule j h) h.2 ≠ 0)
    {x : V → C} (hx : x ∈ A.childSpace d j h) :
    (A.markedChannel d j t).F f h x = A.mean d (schedule j h) h.2 f x := by
  have hn : A.product d (schedule j h) h.2 ≠ 0 := by
    intro hz
    exact hp (by simp [history_mass, hz])
  change (∑ σ ∈ A.space, A.emission d j h.1 σ (h.2,x) * f σ) /
    (∑ σ ∈ A.space, A.emission d j h.1 σ (h.2,x)) = _
  rw [A.emission_fiber d j h f hx, A.emission_card d j h hx, mul_div_cancel_left₀ _ hn]

end Endpoint.History.Frame
end
