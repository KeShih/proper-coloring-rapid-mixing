import Endpoint.MultiProject

/-! # Summation over the orientation slices of a fixed pair -/

open Finset ColoringFiveQuarters
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each coloring occurs in exactly one slice and one orientation of that slice. -/
theorem sum_slices (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
    {a b : ℕ} (ha : Palette.Separate.Valid L a b) (f : ↥(Ω M.support L) → ℝ) :
    (∑ s, f s) = ∑ j : M.Slice L σ with ({j.1.val.2.1,j.1.val.2.2} : Finset ℕ) = {a,b},
      ∑ t, f (lift j t) := by
  rw [sum_sigma']
  symm
  refine sum_bij (fun p _ => lift p.1 p.2) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j,t⟩ hj ⟨k,u⟩ hk he
    have hp := (mem_filter.mp (mem_sigma.mp hj).1).2.trans
      (mem_filter.mp (mem_sigma.mp hk).1).2.symm
    have hjk : j = k := same_slice hp he
    subst k
    exact congrArg (fun z => (⟨j,z⟩ : Σ m : M.Slice L σ, M.Direction L σ m → Bool))
      (slice_injective j he)
  · intro s _
    obtain ⟨j,h₁,h₂,t,ht⟩ := M.find_slice L σ ha s
    exact ⟨⟨j,t⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [h₁,h₂]⟩,
      mem_univ _⟩,ht⟩

end Endpoint.Multi
