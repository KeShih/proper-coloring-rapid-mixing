import Endpoint.Walsh
import Endpoint.Upgrade

/-! # Endpoint reduction with the canonical orientation cubes

The graph, pinning, and original coloring determine the operators in
the first input uniquely. No existential choice of a Walsh decomposition
is required. The second input is the local data of Sections 3 to 11.
-/

namespace Endpoint

open ColoringFiveQuarters
open Pinning

universe u

/-- The outstanding forest estimate on the actual orientation cubes, at
site masses equal to the spare of each surviving site. -/
def CanonicalCurvature : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
    (∀ v, G.degree v + 2 ≤ q) →
    ∀ (s : Finset W) (σ : W → ℕ), σ ∈ Ω G (unifList q) →
      let B := orientationCubes (G := G) (L := unifList q) (s := s) (σ := σ)
      SpareCurvature (Walsh.rows B) (Walsh.weight B)

theorem CanonicalCurvature.walsh (h : CanonicalCurvature.{u}) :
    OrdinaryWalshCurvature.{u} := by
  intro W _ _ _ G _ q hL
  apply Walsh.walshCurvature_of_cubes
  intro s σ hσ
  exact ⟨orientationCubes G (unifList q) s σ, h W G q hL s σ hσ⟩

/-- Conditional on curvature for the explicit cubes and on the local
reveal and routing witnesses. Both inputs remain open. -/
theorem endpoint_of_curvature_and_local (hc : CanonicalCurvature.{u})
    (hl : LocalEstimates.{u}) : Statement.{u} :=
  endpoint_of_local_estimates hc.walsh hl

end Endpoint
