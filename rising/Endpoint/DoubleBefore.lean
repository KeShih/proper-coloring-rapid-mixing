import Endpoint.DoubleCases
import Endpoint.MultiInduct

/-! # Applying the curvature induction hypothesis after vertex deletion -/

open Finset

namespace Endpoint.Multi

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (M : Multi V) (v : V)
  {T : Finset ℕ} {L : V → Finset ℕ} {w : V → ℝ}
  (ih : Before.{u} (Fintype.card V)) (hT : T.card ≤ 3)
  (hL : ∀ i, L i ⊆ T) (hw : ∀ i, i ≠ v → 0 < w i)
  (hg : ∀ d e : Finset V, v ∉ d → v ∉ e →
    (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)

local notation "Y" => {i : V // i ≠ v}

include ih hT hw hg in
theorem before_delete_lists (J : Y → Finset ℕ) (hJ : ∀ i, J i ⊆ T) (τ : Y → ℕ) :
    (M.delete v).Bound J τ (fun i => w i.val) := by
  have hn : Fintype.card Y < Fintype.card V := by
    have := card_contract v
    omega
  exact ih Y hn (M.delete v) T J τ hT hJ _ (fun i => hw _ i.property) (generic_delete v hg)

include ih hT hL hw hg in
theorem before_delete (τ : Y → ℕ) :
    (M.delete v).Bound (fun i => L i.val) τ (fun i => w i.val) :=
  before_delete_lists M v ih hT hw hg _ (fun i => hL i.val) τ

include ih hT hL hw hg in
theorem before_pin (x : Y) {a : ℕ} (ha : a ∈ T) (τ : Y → ℕ) :
    (M.delete v).Bound (Function.update (fun i => L i.val) x {a}) τ (fun i => w i.val) := by
  refine before_delete_lists M v ih hT hw hg _ ?_ τ
  intro i
  by_cases hi : i = x
  · simp [hi, ha]
  · simpa [hi] using hL i.val

include ih hT hL hw hg in
theorem before_contract {x y : Y} (h : x ≠ y) (hxy : ¬ (M.delete v).support.Adj x y)
    (τ : {i : Y // i ≠ y} → ℕ) :
    ((M.delete v).contract h hxy).Bound (contractList h (fun i => L i.val)) τ
      (contractMass h (fun i => w i.val)) := by
  have hn : Fintype.card {i : Y // i ≠ y} < Fintype.card V := by
    have h₁ := card_contract y
    have h₂ := card_contract v
    omega
  refine ih _ hn ((M.delete v).contract h hxy) T _ τ hT ?_ _
    (positive_contractMass h (fun i => hw _ i.property)) (generic_contractMass h (generic_delete v hg))
  intro i a ha
  exact hL i.val.val ((mem_contractList ..).mp ha i.val (by simp))

end Endpoint.Multi
