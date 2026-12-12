import Endpoint.TruePin

/-! # The fibers of partial color observations -/

open Finset ColoringFiveQuarters
namespace Endpoint.PinLaw

abbrev Pin (V C : Type*) := Finset V × (V → Option C)

variable {V C : Type*} [DecidableEq V]

def observe (S : Finset V) (x : V → C) : Pin V C :=
  (S, fun i => if i ∈ S then some (x i) else none)

lemma observe_eq {S : Finset V} {x y : V → C} :
    observe S x = observe S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro h i hi
    simpa [observe,hi] using congrFun (congrArg Prod.snd h) i
  · intro h
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i ∈ S
    · simp [observe,hi,h i hi]
    · simp [observe,hi]

variable [Fintype V] [DecidableEq C]

def space (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (z : Pin V C) : Finset (V → C) :=
  (Ω G L).filter fun y => observe z.1 y = z

lemma mem_space {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {x : V → C} {z : Pin V C} :
    x ∈ space G L z ↔ x ∈ Ω G L ∧ observe z.1 x = z := mem_filter

lemma mem_observe {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {x y : V → C} {S : Finset V} :
    y ∈ space G L (observe S x) ↔ y ∈ Ω G L ∧ ∀ i ∈ S, y i = x i := by
  exact mem_space.trans (and_congr_right fun _ => observe_eq)

end Endpoint.PinLaw
