import Endpoint.ExploreTreeSearch

/-! # Discovery with a fixed rule for scheduling tests

A transcript lists earlier tests and their replies in reverse order.
A scheduling rule sees the root, the transcript and the current log.
In particular it can use the order of discovery and break ties by a
fixed order of block indices. It cannot inspect unseen labels.
-/

namespace Endpoint.Explore.Search

open Finset
noncomputable section

abbrev Transcript (A T : Type*) := List ((A × T) × Finset A)

abbrev Schedule (A T : Type*) :=
  A → Transcript A T → (r : Log A T) → ¬ Done r → {p // Pending r p}

variable {A T : Type*}

def anySchedule : Schedule A T :=
  fun _ _ _ h => Classical.indefiniteDescription _ (not_forall_not.mp h)

variable [DecidableEq A] [DecidableEq T] (M : Search A T)
    (τ : Schedule A T) (V : Finset A) (a : A)

/-- A transcript is realized by the fixed rule and the actual coloring. -/
inductive Run : Log A T → Transcript A T → Prop
  | root (ha : a ∈ V) : Run (start a) []
  | step {r : Log A T} {t : Transcript A T} (hr : Run r t) (hne : ¬ Done r)
      {p : A × T} (hp : (τ a t r hne).val = p) :
      Run (advance r p (M.reply V r p)) ((p, M.reply V r p) :: t)

theorem Run.reached {r : Log A T} {t : Transcript A T}
    (h : M.Run τ V a r t) : M.Reached V a r := by
  induction h with
  | root ha => exact .root ha
  | step _ hne hp ih =>
    exact .step ih (hp ▸ (τ a _ _ hne).property)

end
end Endpoint.Explore.Search
