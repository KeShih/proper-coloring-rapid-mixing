import Endpoint.Transport
import Endpoint.SimpleModes
import Endpoint.MultiInduct
import Endpoint.TripleReduction

/-! # Weighted curvature for simple graphs from multigraph induction -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning
open scoped Classical

namespace Endpoint

universe u

theorem Multi.Bound.energy {V : Type*} [Fintype V] [DecidableEq V]
    {M : Multi V} {L : V → Finset ℕ} {σ : V → ℕ} {w : V → ℝ} (h : M.Bound L σ w) :
    Energy (M.rows L σ) (M.trees L σ) (M.spare L) w := by
  intro c hc f
  have he : M.weight L σ w = fun k => ∑ i ∈ c k, w i := funext (M.weight_eq L σ hc)
  have hcost := h c hc f
  rw [he] at hcost
  exact hcost

theorem Palette.simple_energy {V : Type u} [Fintype V] [DecidableEq V]
    (h : Multi.InductionStep.{u}) (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset ℕ) (L : V → Finset ℕ) (σ : V → ℕ) (hT : T.card ≤ 3) (hL : ∀ i, L i ⊆ T)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w) :
    Energy (Walsh.rows (B G L univ σ)) (Walsh.trees (B G L univ σ))
      (spare G L univ σ) w := by
  have hh := Multi.bound_of_induction h (Multi.ofSimple G) T L σ hT hL w hw hg
  exact hh.energy.transport (SimpleModes.modes G L σ) (SimpleModes.states G L σ)
    (SimpleModes.rows_eq G L σ) (SimpleModes.trees_eq G L σ)
    (fun _ _ _ i _ => SimpleModes.spare_eq G L σ i)

end Endpoint
