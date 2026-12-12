import Endpoint.ActualProhibition
import Endpoint.External.RouteProbabilityStates

/-! # The boundary draws avoid the negative tests of the source -/

open Finset ColoringFiveQuarters Endpoint.External Endpoint.External.Route
  Endpoint.External.RouteModel
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame
open ReportLaw

universe u

variable {V S : Type u} [Fintype V] [LinearOrder V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)
  (u : Fin (actualLaw G h f d j D H b n k₀).lifts)

local notation "F" => (sourceLog G h f d j D H b n k₀ u)
local notation "B" => (actualForbid G h f d j D H b n k₀ u)

theorem actual_run_negB {P : BlockPartition G q}
    {R : Setup P} (hR : R.Valid) (hB : R.forbid = B)
    {l : List (State V)} (hl : l ∈ R.chain.runs 0 R.len R.init)
    (i : V) (hi : i ∈ (F).erased) (v : V) (hv : v ∈ R.bList.toFinset)
    (hp : v ∉ (F).past i) :
    tests ((F).report i) v ≠ .forbid (finColor q (R.at' l R.nB).1 v) := by
  refine actual_negB G h f d j D H b n k₀ u ?_ i hi v hv hp
  intro w hw
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hw
  have hc := R.boundary_choice hR hl hk
  rw [clearChoices, hB, mem_sdiff, avail, mem_filter, unifList, mem_range] at hc
  exact ⟨hc.1.1, fun hmem => hc.2 (mem_union_left _ (mem_union_right _ hmem))⟩

theorem actual_forbid_floor (v : V) : ((B) v).card ≤ ⌊D⌋₊ :=
  Nat.le_floor (actual_forbid_card G h f d j D H b n k₀ u v)

end Endpoint.History.Frame
end
