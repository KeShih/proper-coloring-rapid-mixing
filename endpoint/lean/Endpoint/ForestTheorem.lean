import Endpoint.DegreeStep
import Endpoint.DegreeDistinct
import Endpoint.DoubleTransport

/-! # The three-color induction and its full-palette consequences -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning
open scoped Classical

namespace Endpoint

universe u

namespace Multi

variable {V : Type u} [Fintype V] [DecidableEq V] {M : Multi V}
  {L : V → Finset ℕ} {T : Finset ℕ} {v : V} {x : {i : V // i ≠ v}}

theorem ParallelNeighbor.atVertex (hn : M.ParallelNeighbor v x)
    (σ : V → ℕ) (ih : Before.{u} (Fintype.card V)) (hT : T.card = 3)
    (hL : ∀ i, L i ⊆ T) (hv : L v = T) : M.AtVertex L σ v := by
  apply M.atVertex_of_penalty L σ v
  intro w hw hp hu g z hz
  have hsp : M.spare L v = 1 := by
    rw [Multi.spare, hv, hT, hn.degree]
    norm_num
  simp only [hsp, mul_one]
  let τ : {i : V // i ≠ v} → ℕ := fun i => σ i.val
  exact (hn.pin_cost σ τ ih hT hL hv hw hp hu g).trans
    (hn.generator_lower (w := w) σ τ hT hL hv g z hz)

theorem induction_step : InductionStep.{u} := by
  apply induction_of_three
  intro V _ _ M T L σ hT hL ih
  exact M.degree_step L σ hT hL ih
    (fun _ _ hn => hn.atVertex σ ih hT hL)
    (fun _ _ _ hn => hn.atVertex σ ih hT hL)

end Multi

theorem double_energy : DoubleEnergy.{u} := Multi.induction_step.doubleEnergy

theorem canonical_curvature : CanonicalCurvature.{u} := Multi.induction_step.canonical

theorem ordinary_tree_bound : OrdinaryTreeBound.{u} := canonical_curvature.walsh.tree

theorem list_tree_bound {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) : TreeBound G L :=
  double_energy.tree G L hL

theorem endpoint_of_local (hl : LocalEstimates.{u}) : Statement.{u} :=
  endpoint_of_multigraph_step_and_local Multi.induction_step hl

theorem endpoint_of_reveal (h : RevealEstimates.{u}) : Statement.{u} :=
  endpoint_of_tree_and_reveal ordinary_tree_bound h

end Endpoint
