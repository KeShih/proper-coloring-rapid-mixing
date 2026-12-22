import Endpoint.External.JointSupportWeight
import Endpoint.External.DiscoveryMoment

/-! # Agreement of the island weights in the sweep and the exploration -/

open Finset Endpoint.External.JointSupport Endpoint.External.Discovery
open scoped Classical

namespace Endpoint.Sweep

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
  [DecidableRel G.Adj] {q : ℕ}

/-- The two choices of a minimum row give the same weight by comparison
with the common weight on the induced graph. -/
theorem discovery_weight (Y : Finset W) (z : Finset W × Finset W) :
    weight G q Y z = islandWeight G q wC Y z := by
  by_cases hz : z.1 ⊆ Y ∧ z.2 ⊆ Y
  · rw [weight_inside Y hz.1 hz.2, islandWeight_eq q wC Y z hz]
    have he (A : Finset W) : (Y.attach.filter fun v : ↥Y => (v : W) ∈ A) =
        A.subtype (· ∈ (Y : Set W)) := by
      ext v
      simp only [mem_filter, mem_attach, true_and, mem_subtype]
    exact congrArg₂ (Endpoint.Support.weight (Endpoint.Order.inside G Y) q wC) (he _) (he _)
  · rw [weight, if_neg (fun h => hz ⟨h.1,h.2.1⟩), islandWeight,
      if_neg (fun h => hz ⟨h.1,h.2.1⟩)]

end Endpoint.Sweep
