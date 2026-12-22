import Endpoint.TerminalForestCore

/-! # Enumerating the union of all terminal inversions -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Routing
open scoped Classical
noncomputable section

namespace Endpoint.TerminalForest.Model

universe u

variable {V H : Type u} [Fintype V] [DecidableEq V] [Fintype H]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {f : (V → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} (M : Model t)

local notation "X" => (V → Fin q)
local notation "Y" => (H × Fin t.pins)

/-- Each index identifies exactly one ordered pair at one history. -/
abbrev Index := Σ z : Y, ↥(M.pairs z)

def index : Fin (Fintype.card M.Index) ≃ M.Index := (Fintype.equivFin M.Index).symm

abbrev owner (i : Fin (Fintype.card M.Index)) := (M.index i).1

abbrev pair (i : Fin (Fintype.card M.Index)) := (M.index i).2.val

lemma sum_owned (z : Y) (g : Y → X × X → ℝ) :
    (∑ i with M.owner i = z, g (M.owner i) (M.pair i)) =
      ∑ e ∈ M.pairs z, g z e := by
  rw [sum_filter]
  let F := fun i : M.Index => if i.1 = z then g i.1 i.2.val else 0
  change (∑ i, F (M.index i)) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  simp only [F, ← ite_sum_zero, sum_ite_eq', mem_univ, if_true]
  exact sum_attach _ _

def edges : TerminalEdges t where
  count := Fintype.card M.Index
  history := M.owner
  left i := M.encode (M.pair i).1
  right i := M.encode (M.pair i).2
  left_mem i := (M.endpoints _ (M.index i).2.property).1
  right_mem i := (M.endpoints _ (M.index i).2.property).2
  weight i := M.coefficient (M.owner i) (M.pair i)
  nonneg i := M.coefficient_nonneg _ (M.index i).2.property
  curvature z := (M.curvature z).trans_eq (M.sum_owned z (fun y e =>
    M.coefficient y e * (t.value y (M.encode e.1) - t.value y (M.encode e.2)) ^ 2)).symm

theorem endpoints_tree (i : Fin M.edges.count) :
    TreeFlip (M.graph (M.edges.history i)) univ
      (M.encode.symm (M.edges.left i)) (M.encode.symm (M.edges.right i)) := by
  simp only [edges, Equiv.symm_apply_apply]
  exact (M.mem_pairs _ (M.index i).2.property).2

end Endpoint.TerminalForest.Model
