import Endpoint.ForestTheorem
import Endpoint.TruePin
import Endpoint.RootLists
import Endpoint.BlockApplication
import Endpoint.External.BlockScales

/-! # Applications of the forest estimate to pins, islands and block updates -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.External
open scoped Classical

namespace Endpoint

universe u

section Pins

variable {V : Type u} {C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj]

theorem root_tree_bound (L : V → Finset C) (hL : TruePin.Admissible G L) :
    RootTreeBound G L := by
  let e : C ↪ ℕ := (Fintype.equivFin C).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  apply rootTreeBound_of_map G L e
  apply double_energy.remaining.rootTreeBound
  intro i
  simpa only [card_map] using hL i

theorem pin_retention {L : V → Finset C} (hL : TruePin.Admissible G L)
    (hne : (Ω G L).Nonempty) {H : Finset V} {c : ℝ} (hc : 0 < c)
    (hg : TruePin.Good G L H c) (f : (V → C) → ℝ)
    {k₀ D : ℕ} (hstart : 2 ≤ c * ((k₀ : ℝ) + 1)) (hD : 2 ≤ c * D) :
    finVar (Ω G L) f ≤ ((H.card : ℝ) + 1)^D *
      TruePin.remaining G L H f (min H.card k₀) :=
  TruePin.polynomial_retention (root_tree_bound G) hL hne hc hg f hstart hD

end Pins

theorem dense_island_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (L : V → Finset ℕ),
        (∀ v, L v ⊆ range q) → (∀ v, G.degree v + 2 ≤ (L v).card) →
        999 * q ≤ 1000 * Fintype.card V → 1000 * Fintype.card V ≤ 1001 * q →
        (∀ v, 1000 * (Fintype.card V - 1 - G.degree v) ≤ q) →
        HasUnitRateGap G L (c / (q : ℝ) ^ 80) :=
  double_energy.remaining.island

theorem block_comparison {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (P : BlockPartition G q)
    (hdeg : ∀ v, G.degree v + 2 ≤ q) (f : (V → ℕ) → ℝ) :
    ∑ x : ↥(Ω G (unifList q)), (1 / ((Ω G (unifList q)).card : ℝ)) *
        Routing.departure (fun y : ↥(Ω G (unifList q)) => f y) (blockMean P f) x ≤
      blockC.{u} * (q : ℝ) ^ 80 * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) :=
  double_energy.terminal_block P hdeg f

end Endpoint
