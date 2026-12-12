import Endpoint.PaletteTwoHopIndirectLocal
import Endpoint.PaletteTwoHopIndirectSum

/-! # Weighted two-hop redraw bound for singleton vertices -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (S : Finset V)

/-- Bound the weighted number of good paths by the direct redraw term and
the total single-site energy. The test function need not be normalized. -/
theorem indirect (hd : ∀ i, G.degree i + 2 ≤ P.card) (r : ℝ) (f : (V → C) → ℝ) :
    test G P f (fun x => ∑ s ∈ S, taper G P r x s * Uplus G P S x s) ≤
      24 * P.card * test G P f (fun x => ∑ s ∈ S, taper G P r x s * Ftot G P S x s) +
      8 * (P.card : ℝ)^2 * energy G P f := by
  apply indirect_sum G P S hd r f
  intro s _ w hw l hl
  exact indirect_step G P S hd r f ((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1) hl

end Endpoint.TwoHop
