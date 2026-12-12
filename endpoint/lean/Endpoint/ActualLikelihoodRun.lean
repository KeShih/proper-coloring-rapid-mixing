import Endpoint.ActualLikelihoodOpposite
import Endpoint.ActualLikelihoodRecorded
import Endpoint.ActualProhibitionRun
import Endpoint.External.RouteProbabilitySupport

/-! # Opposite lifts for actual runs of the terminal route chain -/

open Finset ColoringFiveQuarters Endpoint.Order Endpoint.External.Route
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame
open ReportLaw Endpoint.External Endpoint.External.RouteModel

universe u

variable {V S : Type u} [Fintype V] [LinearOrder V] [Nonempty V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)
  (hdeg : ∀ i, G.degree i + 2 ≤ q)

local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "M" => (actualModel G h f d j D H b n k₀ hdeg)

variable (e : Fin (actualModel G h f d j D H b n k₀ hdeg).edges.count) (s : Bool) (u : Fin (actualLaw G h f d j D H b n k₀).lifts)
    (hs : (actualLaw G h f d j D H b n k₀).outcome u = (actualModel G h f d j D H b n k₀ hdeg).edges.finish e s)

local notation "x" => (sourceColor G h f d j D H b n k₀ u)
local notation "T" => (TerminalForest.Model.tree M e s)
local notation "α" => (TerminalForest.Model.first M e s)
local notation "β" => (TerminalForest.Model.second M e s)

include hs

/-- The boundary draw rule, edge orientation and availability floor imply
every test used in the comparison of history probabilities. -/
theorem actual_run_tests
    {Q : BlockPartition G q} {R : Setup Q} {a₀ q₀ : ℝ}
    (hR : R.Valid) (h₁ : R.a = (α).val) (h₂ : R.b = (β).val) (hT : R.T = T)
    (hX : R.X = x) (hF : R.forbid = actualForbid G h f d j D H b n k₀ u)
    (hf : ∀ t : S, 2 * (a₀ * q₀) ≤ ((avail G (unifList q) x (j t)).card : ℝ))
    {l : List (State V)} (hl : l ∈ R.chain.runs 0 R.len R.init) :
    RecordedTests G h f d j D H b n k₀ u R.a R.b R.T R.bList (R.at' l R.nB).1 a₀ q₀ := by
  have hb := hR.boundary
  rw [h₁,h₂,hT,hX] at hb
  rw [h₁,h₂,hT]
  exact actual_recorded_tests G h f d j D H b n k₀ hdeg e s u hs hb
    (actual_floor G h f d j D H b n k₀ u hf)
    (actual_run_negB G h f d j D H b n k₀ u hR hF hl)

/-- Every run admits a positive destination lift of its opposite coloring
over the same observed history at the other end of the chosen edge. -/
theorem actual_run_lift
    {Q : BlockPartition G q} {R : Setup Q} {a₀ q₀ : ℝ}
    (hR : R.Valid) (h₁ : R.a = (α).val) (h₂ : R.b = (β).val) (hT : R.T = T)
    (hX : R.X = x) (hF : R.forbid = actualForbid G h f d j D H b n k₀ u)
    (hf : ∀ t : S, 2 * (a₀ * q₀) ≤ ((avail G (unifList q) x (j t)).card : ℝ))
    {l : List (State V)} (hl : l ∈ R.chain.runs 0 R.len R.init)
    (b₀ : Fin Q.blocks) (hD : D ≤ a₀ * q₀) (ha : 0 < a₀) (hq : 0 < q₀)
    (hdegree : ∀ i, (G.degree i : ℝ) ≤ q₀) :
    ∃ v : Fin (L).lifts, ((L).joint.base v).val = (R.toMeeting l b₀).dagger ∧
      (L).history v = (L).history u ∧ (L).outcome v = (M).edges.finish e (!s) := by
  have ht := actual_run_tests G h f d j D H b n k₀ hdeg e s u hs hR h₁ h₂ hT hX hF hf hl
  have ho := R.toMeeting_opp hR hl b₀
  rw [h₁,h₂,hT,hX] at ho
  rw [h₁,h₂,hT] at ht
  obtain ⟨v,hv,hh,hd,_⟩ := actual_edge_lift G h f d j D H b n k₀ hdeg e s u hs ho
    hD ha hq hdegree ht le_rfl
  refine ⟨v,?_,hh,hd⟩
  change _ = opposite R.a R.b R.T R.bList (R.at' l R.nB).1 R.X
  rw [h₁,h₂,hT,hX]
  exact hv

end Endpoint.History.Frame
end
