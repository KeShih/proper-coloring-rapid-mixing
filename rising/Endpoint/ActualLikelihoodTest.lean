import Endpoint.ActualLikelihoodProjection

/-! # Tests on surviving coordinates of a feasible branch -/

open Finset

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V) (h : Record S V C t)

/-- Reports test the original color at every slot still real when the
report was issued, including slots erased at later steps. -/
theorem path_test_base (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : A.mass d (schedule j h) h.2 ≠ 0)
    (x : V → C) (hx : A.path d (schedule j h) h.2 x ≠ 0)
    (i : V) (hi : i ∈ (A.reportLog d j h).erased)
    (v : V) (hv : v ∉ (A.reportLog d j h).past i) :
    (ReportLaw.tests ((A.reportLog d j h).report i) v).check (some (x v)) = true := by
  rw [A.path_likelihood d j h horig hm x, Routing.likelihood] at hx
  have hi' := (prod_ne_zero_iff.mp hx) i hi
  unfold ReportLaw.mass at hi'
  split at hi'
  · rename_i hall
    simpa only [Routing.readSlots, if_neg hv] using hall v
  · exact (hi' (zero_div _)).elim

/-- Every recorded test on a surviving coordinate is satisfied by every
legal terminal coloring. -/
theorem path_test (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : A.mass d (schedule j h) h.2 ≠ 0)
    (σ : V → C) (hσ : σ ∈ (A.endFrame d j h).space)
    (i : V) (hi : i ∈ (A.reportLog d j h).erased)
    (v : V) (hv : v ∉ (A.reportLog d j h).erased) :
    (ReportLaw.tests ((A.reportLog d j h).report i) v).check (some (σ v)) = true := by
  obtain ⟨x,_,hx,rfl⟩ := A.projected_witness d j h hm σ hσ
  rw [A.projected_log d j h x v, if_neg hv]
  exact A.path_test_base d j h horig hm x hx i hi v fun hh => hv (A.past_subset d j h i hh)

end Endpoint.History.Frame
