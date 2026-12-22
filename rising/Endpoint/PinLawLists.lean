import Endpoint.PinLawDefs
import Endpoint.ForestApplications

/-! # List representation and the tree estimate after observing colors -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.PinLaw

variable {V C : Type*}

/-- Replace each observed list by the singleton of its recorded color. -/
def lists (L : V → Finset C) (z : Pin V C) (i : V) : Finset C :=
  match z.2 i with
  | none => L i
  | some c => {c}

variable [DecidableEq V] [Fintype V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

omit [DecidableEq C] [DecidableEq V] in
theorem admissible (hL : TruePin.Admissible G L) (z : Pin V C) :
    TruePin.Admissible G (lists L z) := by
  intro i
  unfold lists
  cases z.2 i
  · exact hL i
  · exact Or.inl (card_singleton _).le

theorem space_observe (S : Finset V) {x : V → C} (hx : x ∈ Ω G L) :
    space G L (observe S x) = Ω G (lists L (observe S x)) := by
  ext y
  rw [mem_observe, mem_Ω_iff, mem_Ω_iff]
  constructor
  · rintro ⟨⟨hl, he⟩, hxy⟩
    refine ⟨fun i => ?_, he⟩
    by_cases hi : i ∈ S
    · simp [lists, observe, hi, hxy i hi]
    · simpa [lists, observe, hi] using hl i
  · rintro ⟨hl, he⟩
    have hxy : ∀ i ∈ S, y i = x i := fun i hi => by
      simpa [lists, observe, hi] using hl i
    refine ⟨⟨fun i => ?_, he⟩, hxy⟩
    by_cases hi : i ∈ S
    · rw [hxy i hi]
      exact ((mem_Ω_iff ..).mp hx).1 i
    · simpa [lists, observe, hi] using hl i

theorem space_eq {z : Pin V C} (hz : (space G L z).Nonempty) :
    space G L z = Ω G (lists L z) := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨hx, he⟩ := mem_space.mp hx
  exact he ▸ space_observe z.1 hx

variable [Fintype C]

theorem treeBound (hL : TruePin.Admissible G L) (z : Pin V C) :
    RootTreeBound G (lists L z) :=
  root_tree_bound G _ (admissible hL z)

/-- The tree bound in the exact fiber of a feasible pin. -/
theorem variance_le (hL : TruePin.Admissible G L) {z : Pin V C} {x : V → C}
    (hx : x ∈ space G L z) (f : (V → C) → ℝ) :
    finVar (space G L z) f ≤
      (∑ e ∈ inversions G (lists L z) univ x, (f e.1 - f e.2) ^ 2 /
        (∑ i ∈ changed univ e.1 e.2, ((lists L z i).card - (G.degree i : ℝ)))) /
          (2 * (space G L z).card) := by
  have he := space_eq (show (space G L z).Nonempty from ⟨x, hx⟩)
  rw [he] at hx ⊢
  exact treeBound hL z x hx f

end Endpoint.PinLaw
