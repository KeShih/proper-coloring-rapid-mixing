import Endpoint.MultiCases
import Endpoint.MultiLeaf
import Endpoint.MultiTwoLeaf

/-! # Closing the induction below degree two -/

open Finset ColoringFiveQuarters Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi

universe u

theorem degree_step {V : Type u} [Fintype V] [DecidableEq V] (M : Multi V)
    (L : V → Finset ℕ) (σ : V → ℕ) {T : Finset ℕ} (hT : T.card = 3)
    (hL : ∀ i, L i ⊆ T) (ih : Before.{u} (Fintype.card V))
    (hparallel : ∀ v x, M.ParallelNeighbor v x → L v = T → M.AtVertex L σ v)
    (hdistinct : ∀ v x y, M.TwoNeighbors v x y → L v = T → M.AtVertex L σ v) :
    M.Step L σ :=
  M.step_by_degree L σ hT hL
    (M.leaf_bracket L σ ih hT hL)
    (M.twoLeaf_bracket L σ ih hT hL)
    hparallel hdistinct

end Endpoint.Multi
