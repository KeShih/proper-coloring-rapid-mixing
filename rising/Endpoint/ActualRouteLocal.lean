import Endpoint.ActualLikelihoodRun
import Endpoint.RouteLocal

/-! # Source conditions for the routes at an actual terminal edge -/

open Finset ColoringFiveQuarters Endpoint.Routing Endpoint.External Endpoint.External.Route
  Endpoint.External.RouteModel
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

variable {V S : Type u} [Fintype V] [LinearOrder V] [Nonempty V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)
  (hdeg : ∀ i, G.degree i + 2 ≤ q)

local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "M" => (actualModel G h f d j D H b n k₀ hdeg)
local notation "E" => (TerminalForest.Model.edges M)
local notation "inc" => (actual_incidence G h f d j D H b n k₀ hdeg)

variable (good : Fin (E).count → Fin (L).lifts → Bool) {P : BlockPartition G q}
  {a : ℝ} {A : ℕ}
local notation "Z" => (TerminalEdges.lifts E inc good)


structure Prepared (a : ℝ) (A : ℕ) (e : Fin (E).count) (s : Bool) (u : Fin (L).lifts)
    (R : Setup P) : Prop where
  valid : R.Valid
  numeric : R.Numeric A
  donors : ∀ l ∈ R.chain.runs 0 R.tD R.init, R.DonorInputs (R.at' l R.tD).1
  base : R.X = sourceColor G h f d j D H b n k₀ u
  first : R.a = ((M).first e s).val
  second : R.b = ((M).second e s).val
  tree : R.T = (M).tree e s
  forbid : R.forbid = actualForbid G h f d j D H b n k₀ u
  floor : ∀ t : S, 2 * (a * q) ≤
    ((avail G (unifList q) (sourceColor G h f d j D H b n k₀ u) (j t)).card : ℝ)

theorem actual_route_local (ha : 0 < a) (hD : D ≤ a * q) (b₀ : Fin P.blocks)
    {e : Fin (E).count} {s : Bool} {u : Fin (L).lifts} {R : Setup P}
    (hs : (L).outcome u = (E).finish e s)
    (hR : Prepared G h f d j D H b n k₀ hdeg a A e s u R)
    (l : List (State V)) (hl : l ∈ R.chain.runs 0 R.len R.init) :
    ∃ v : Fin (L).lifts, ((L).joint.base v).val = (R.toMeeting l b₀).dagger ∧
      (L).outcome v = (E).finish e (!s) := by
  have hd (i : V) : (G.degree i : ℝ) ≤ q := Nat.cast_le.mpr (by have := hdeg i; omega)
  obtain ⟨v,hv,_,he⟩ := actual_run_lift G h f d j D H b n k₀ hdeg e s u hs
    hR.valid hR.first hR.second hR.tree hR.base hR.forbid hR.floor hl b₀
    hD ha (Nat.cast_pos.mpr (NeZero.pos q)) hd
  exact ⟨v,hv,he⟩

end Endpoint.History.Frame
