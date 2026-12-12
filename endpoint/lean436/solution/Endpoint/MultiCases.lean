import Endpoint.DoubleCases
import Endpoint.MultiInduct

/-! # Exhaustive induction at a site of positive spare -/

open Finset ColoringFiveQuarters Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ)

def AtVertex (v : V) : Prop :=
  ∀ w : V → ℝ, w v = 0 → (∀ i, i ≠ v → 0 < w i) →
    (∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f) →
    ∀ d, Wins (M.trees L σ) (fun E => ∑ i ∈ E, w i) d →
      Bracket (M.rows L σ) (M.weight L σ w)
        (fun k => ∑ i ∈ d k, M.spare L i) (M.project L v) (M.spare L v)

theorem step_by_degree {T : Finset ℕ} (ht : T.card = 3) (hL : ∀ i, L i ⊆ T)
    (hleaf : ∀ v, 0 < M.spare L v → (M.degree v = 0 ∨ M.degree v = 1 ∧ L v = T) →
      M.AtVertex L σ v)
    (htwo : ∀ v, M.degree v = 1 → (L v).card = 2 → M.AtVertex L σ v)
    (hparallel : ∀ v x, M.ParallelNeighbor v x → L v = T → M.AtVertex L σ v)
    (hdistinct : ∀ v x y, M.TwoNeighbors v x y → L v = T → M.AtVertex L σ v) :
    M.Step L σ := by
  intro _ v hv
  have hm := card_le_card (hL v)
  have hn : M.degree v < (L v).card := by
    rw [spare, sub_pos] at hv
    exact_mod_cast hv
  rcases show M.degree v = 0 ∨ M.degree v = 1 ∨ M.degree v = 2 by omega with h|h|h
  · exact hleaf v hv (.inl h)
  · by_cases hh : (L v).card = 2
    · exact htwo v h hh
    exact hleaf v hv (.inr ⟨h, eq_of_subset_of_card_le (hL v) (by omega)⟩)
  · have he := (degree_two_full ht.le (hL v) h hv).2.1
    rcases degree_two_cases h with ⟨x, hx⟩ | ⟨x, y, hxy⟩
    · exact hparallel v x hx he
    · exact hdistinct v x y hxy he

/-- Add colors that occur in no list before performing the induction. -/
theorem induction_of_three
    (h : ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (N : Multi W) (T : Finset ℕ) (J : W → Finset ℕ) (τ : W → ℕ),
      T.card = 3 → (∀ i, J i ⊆ T) → Before.{u} (Fintype.card W) → N.Step J τ) :
    InductionStep.{u} := by
  intro W _ _ N T J τ hT hJ ih
  have h3 : 3 ≤ (T ∪ range 3).card := by
    simpa using card_le_card (show range 3 ⊆ T ∪ range 3 from subset_union_right)
  obtain ⟨U, hs, _, hu⟩ := exists_subsuperset_card_eq subset_union_left hT h3
  exact h W N U J τ hu (fun i => (hJ i).trans hs) ih

end Endpoint.Multi
