import Endpoint.OrientedRoute
import Endpoint.ActualRouteLocal

/-! # The oriented comparison for actual source and destination histories -/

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

variable {P : BlockPartition G q}
  {a : ℝ} {A : ℕ}

theorem actual_oriented (ha : 0 < a) (hD : D ≤ a * q) (b₀ : Fin P.blocks)
    {e : Fin (E).count} {s : Bool} {u : Fin (L).lifts} {R : Setup P}
    (hs : (L).outcome u = (E).finish e s)
    (hR : Prepared G h f d j D H b n k₀ hdeg a A e s u R)
    {l₀ : ℕ} {B : ℝ} (hl₀ : R.T.card ≤ l₀) (hB : (R.T.card : ℝ) + R.bList.length ≤ B) :
    (M).Oriented A l₀ a B b₀ e s u R := by
  refine ⟨hR.valid,hR.numeric,hR.donors,hR.base,hR.first,hR.second,hR.tree,
    hl₀,hB,actual_route_local G h f d j D H b n k₀ hdeg ha hD b₀ hs hR,?_⟩
  intro l hl v hX hh
  have ht := actual_run_tests G h f d j D H b n k₀ hdeg e s u hs
    hR.valid hR.first hR.second hR.tree hR.base hR.forbid hR.floor hl
  change _ = opposite R.a R.b R.T R.bList (R.at' l R.nB).1 R.X at hX
  rw [hR.base] at hX ⊢
  exact ⟨actual_history_factor G h f d j D H b n k₀ u v hD hh hX ht⟩

end Endpoint.History.Frame
