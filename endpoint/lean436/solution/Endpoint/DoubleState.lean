import Endpoint.DoubleAction

/-! # The pair action on a function of the deleted coloring -/

open Finset ColoringFiveQuarters

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {v : V} {x y : {i : V // i ≠ v}} {L : V → Finset ℕ}
  {p : Finset ℕ} {w : V → ℝ}

local notation "Y" => {i : V // i ≠ v}
local notation "J" => (L ∘ Subtype.val)
local notation "N" => (delete M v)
local notation "r" => (w ∘ Subtype.val)

variable (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)
  (hp : p.card = 2) (hL : p ⊆ L v) (hw : w v = 0)
  (g : ({i : V // i ≠ v} → ℕ) → ℝ) (s : ↥(Ω M.support L))

include hp hL hw in
/-- The deletion action applies in every case other than a path entirely
colored from the selected pair. -/
theorem TwoNeighbors.action_delete (hn : M.TwoNeighbors v x y)
    (h : ¬ (s.val v ∈ p ∧ s.val x.val ∈ p ∧ s.val y.val ∈ p)) :
    M.doubleAction L σ w p (fun t => g (offCenter v t).val) s =
      (N).doubleAction J τ r p (fun u => g u.val) (offCenter v s) := by
  rcases hn.pair_cases hp s with hr | hr | hr | ⟨hxy, u, hr⟩
  · refine passive_doubleAction σ τ hp _ _ ?_ hr
    exact fun _ _ e => congrArg g (funext e.color)
  · refine leaf_doubleAction σ τ hp hL hw _ _ ?_ hr
    exact fun _ _ e => congrArg g (funext e.color)
  · refine leaf_doubleAction σ τ hp hL hw _ _ ?_ hr
    exact fun _ _ e => congrArg g (funext e.color)
  · apply (h ⟨hr.2.1, ?_, ?_⟩).elim
    · simpa [hr.1 x] using hr.2.2
    · simpa [hr.1 y] using hr.2.2

include hp hL hw in
theorem TwoNeighbors.action_unequal (hn : M.TwoNeighbors v x y)
    (h : s.val x.val ≠ s.val y.val) :
    M.doubleAction L σ w p (fun t => g (offCenter v t).val) s =
      (N).doubleAction J τ r p (fun u => g u.val) (offCenter v s) :=
  hn.action_delete σ τ hp hL hw g s fun e => h (hn.same_color hp s e.1 e.2.1 e.2.2)

include hp hL hw in
/-- The common endpoint color and the center color select the contracted action. -/
theorem TwoNeighbors.action_contract (hn : M.TwoNeighbors v x y)
    (τ' : {i : Y // i ≠ y} → ℕ)
    (hv : s.val v ∈ p) (hx : s.val x.val ∈ p) (hy : s.val y.val ∈ p) :
    ∃ hxy, ∃ u, joinedMatch v hn.ne hxy L p s u ∧
      M.doubleAction L σ w p (fun t => g (offCenter v t).val) s =
        ((N).contract hn.ne hxy).doubleAction (contractList hn.ne J) τ'
          (contractMass hn.ne r) p (fun t => g (t.val ∘ merge hn.ne)) u := by
  obtain ⟨hxy, u, hr⟩ := hn.joined hp s hv hx hy
  refine ⟨hxy, u, hr, joined_doubleAction σ hn.ne hxy τ' hn hp hL hw _ _ ?_ hr⟩
  exact fun _ _ e => congrArg g (funext e.1)

include hp in
/-- With two parallel edges the center freezes its neighbor precisely
when the center participates in the pair. -/
theorem ParallelNeighbor.action (hn : M.ParallelNeighbor v x) :
    M.doubleAction L σ w p (fun t => g (offCenter v t).val) s =
      if s.val v ∈ p then
        (N).doubleAction (Function.update J x {s.val x.val}) τ r p
          (fun u => g u.val) (pinNeighbor v x s)
      else (N).doubleAction J τ r p (fun u => g u.val) (offCenter v s) := by
  split
  · rename_i hv
    refine passive_doubleAction σ τ hp _ _ ?_
      (passive_parallel hn hp (fun _ => rfl) hv _)
    exact fun _ _ e => congrArg g (funext e.color)
  · rename_i hv
    refine passive_doubleAction σ τ hp _ _ ?_
      (passive_outside (fun _ => rfl) hv)
    exact fun _ _ e => congrArg g (funext e.color)

end Endpoint.Multi
