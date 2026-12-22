import Endpoint.PaletteFloor
import Endpoint.UniformReveal

/-! # The scheduled sites and the exception event on the original graph -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.History Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.PaletteFloor

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] {q : ℕ} (h : ∀ i, G.degree i < Fintype.card (Fin q))
  (S : Finset V) (ζ : ℝ)

def candidates : Finset V := S.filter fun x => ζ * q ≤ degreeIn G S x

local notation "A" => (Frame.initial G h)
local notation "j" => (Function.Embedding.subtype (· ∈ S))

theorem near_card (v : V) :
    (((A).near j v).card : ℝ) = degreeIn G S v := by
  have he : ((A).near j v).map j = G.neighborFinset v ∩ S := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hk).2.1.symm,
        k.property⟩
    · intro hi
      obtain ⟨hv,hi⟩ := mem_inter.mp hi
      exact mem_map.mpr ⟨⟨i,hi⟩, mem_filter.mpr ⟨mem_univ _,
        ((G.mem_neighborFinset _ _).mp hv).symm,trivial⟩,rfl⟩
  unfold degreeIn size
  exact_mod_cast (card_map _).symm.trans (congrArg card he)

theorem near_candidates : ∀ v ∈ candidates (q := q) G S ζ,
    ζ * q ≤ ((A).near j v).card := by
  intro v hv
  rw [near_card]
  exact (mem_filter.mp hv).2

def badOn (q : ℕ) (α : ℝ) (x : V → Fin q) : Prop :=
  lowEvent G q S (α*q) (Fin.val ∘ x)

theorem covers_low {α a : ℝ} (ha : 3*a ≤ α) :
    ∀ x ∈ (A).space, ∀ i, i ∈ Set.range j →
      (availCard (A).graph (A).palette x i : ℝ) < 3 * (a * q) → badOn G S q α x := by
  rintro x _ i ⟨k, rfl⟩ hi
  refine ⟨k.val,k.property,?_⟩
  rw [Frame.initial_availCard G h] at hi
  exact hi.le.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))

theorem badOn_mean (α : ℝ) (f : (V → ℕ) → ℝ) :
    finE (A).space (exception (badOn G S q α) (fun x => f (Fin.val ∘ x))) =
      finE (Ω G (unifList q)) (exception (lowEvent G q S (α*q)) f) := by
  rw [← Frame.initial_finE G h]
  refine finE_congr _ fun x _ => ?_
  by_cases hx : lowEvent G q S (α*q) (Fin.val ∘ x) <;> simp [exception,badOn,hx]

end Endpoint.PaletteFloor
