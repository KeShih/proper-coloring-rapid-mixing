import Endpoint.TerminalConditional
import Endpoint.TerminalOutcome
import Endpoint.TerminalForestPins

/-! # Concrete terminal law and comparison edges -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)

local notation "A" => (initial G h)
local notation "F" => (fun x : V → Fin q => f (Fin.val ∘ x))
local notation "X" => {x // x ∈ Ω G (unifList q)}
local notation "R" => (Record S V (Fin q) n)

local notation "J" => (jointLift G h f d j D H b n k₀)
local notation "P" => (PinLaw.Pin V (Fin q))

local notation "I" => (indexed G h f d j D H b n k₀)

def actualLaw : TerminalLaw G q f ((A).acceptedProfile d j F D H b n) k₀ :=
  (I).encode

local notation "L" => (actualLaw G h f d j D H b n k₀)

theorem actual_load (ht : n ≤ Fintype.card S) (x : X) :
    Routing.load (L).joint.joint (L).joint.base x ≤ 1 / (Ω G (unifList q)).card :=
  ((I).load_eq x).trans_le (jointLift_load G h f d j D H b n k₀ ht x)

theorem actual_outcome (z : R × Fin (L).pins) (l : Fin (L).labels) (hl : l ∈ (L).space z) :
    (L).probability z / ((L).space z).card ≤ (L).outcomeMass (z,l) := by
  apply (I).uniform_outcome _ z l hl
  intro r u g
  refine Eq.trans ?_ (pin_conditional G h f d j D H b n k₀ r u g)
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t.val.2.1 = r ∧ t.val.2.2 = u <;> simp only [indexed, ht, if_false]

variable [Nonempty V]

def actualModel (hdeg : ∀ i, G.degree i + 2 ≤ q) : TerminalForest.Model (L) :=
  (A).pinModel d j (L) (Fintype.equivFin P) (Fintype.equivFin (V → Fin q))
    (fun _ hv => (hv trivial).elim) (by simpa [initial] using hdeg) (fun _ => rfl)

theorem actual_incidence (hdeg : ∀ i, G.degree i + 2 ≤ q) :
    (actualModel G h f d j D H b n k₀ hdeg).edges.IncidenceBound
      ((Fintype.card V : ℝ) * q) :=
  (actualModel G h f d j D H b n k₀ hdeg).incidence
    (actual_outcome G h f d j D H b n k₀)

end Endpoint.History.Frame
