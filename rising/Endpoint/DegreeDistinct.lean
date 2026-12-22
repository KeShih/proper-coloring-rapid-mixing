import Endpoint.DegreeCosts
import Endpoint.MultiSigns
import Endpoint.DoubleGenerator

/-! # The boundary estimate for two distinct neighbors -/

open Finset ColoringFiveQuarters Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {M : Multi V}
  {L : V → Finset ℕ} {T : Finset ℕ} {v : V} {x y : {i : V // i ≠ v}}

theorem TwoNeighbors.atVertex (hn : M.TwoNeighbors v x y)
    (σ : V → ℕ) (ih : Before.{u} (Fintype.card V)) (hT : T.card = 3)
    (hL : ∀ i, L i ⊆ T) (hv : L v = T) : M.AtVertex L σ v := by
  apply M.atVertex_of_penalty L σ v
  intro w hw hp hu g z hz
  have hsp : M.spare L v = 1 := by
    rw [Multi.spare, hv, hT, hn.degree]
    norm_num
  simp only [hsp, mul_one]
  let τ : {i : V // i ≠ v} → ℕ := fun i => σ i.val
  by_cases hxy : (M.delete v).support.Adj x y
  · exact (hn.adjacent_cost σ τ ih hT hL hv hw hp hu g hxy).trans
      (hn.generator_adj σ τ hT hL hv hw g z hz hxy)
  · let τ' : {i : {i : V // i ≠ v} // i ≠ y} → ℕ := fun i => τ i.val
    have hs := Signs.slices_of_generic hn.ne hxy (L ∘ Subtype.val) τ τ'
      (fun i => hp i.val i.property) (generic_delete v hu)
    exact (hn.contracted_cost σ τ ih hT hL hv hw hp hu g hxy τ' (fun p _ => hs p g)).trans
      (hn.generator_lower σ τ hT hL hv hw g z hz hxy τ')

end Endpoint.Multi
