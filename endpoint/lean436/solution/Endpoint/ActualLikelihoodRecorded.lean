import Endpoint.ActualLikelihoodBoundary
import Endpoint.ActualLikelihoodLive
import Endpoint.ActualLikelihoodTest

/-! # Recorded tests for a lifted terminal inversion -/

open Finset ColoringFiveQuarters Endpoint.Order Endpoint.External.Route
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame
open ReportLaw

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)
  (hdeg : ∀ i, G.degree i + 2 ≤ q)

local notation "A" => (initial G h)
local notation "J" => (jointLift G h f d j D H b n k₀)
local notation "P" => (PinLaw.Pin V (Fin q))
local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "E" => (Fintype.equivFin (JointExperiment.Support J))
local notation "M" => (actualModel G h f d j D H b n k₀ hdeg)

variable (e : Fin (actualModel G h f d j D H b n k₀ hdeg).edges.count) (s : Bool) (u : Fin (actualLaw G h f d j D H b n k₀).lifts)
    (hs : (actualLaw G h f d j D H b n k₀).outcome u = (actualModel G h f d j D H b n k₀ hdeg).edges.finish e s)

local notation "x" => (sourceColor G h f d j D H b n k₀ u)
local notation "r" => (sourceRecord G h f d j D H b n k₀ u)
local notation "F" => (sourceLog G h f d j D H b n k₀ u)
local notation "T" => (TerminalForest.Model.tree M e s)
local notation "α" => (TerminalForest.Model.first M e s)
local notation "β" => (TerminalForest.Model.second M e s)
local notation "σ" => (TerminalForest.Model.endpoint M e s)
local notation "τ" => (TerminalForest.Model.endpoint M e (!s))
include hs

/-- The two endpoint colorings rule out positive prescriptions on the tree
and negative tests against its flipped colors. A boundary vertex is erased,
so a positive prescription cannot have pinned it either. -/
theorem actual_recorded_tests {l : List V} {c : V → ℕ} {a₀ q₀ : ℝ}
    (hb : l.toFinset = pairBoundary G (α).val (β).val T x)
    (hf : ∀ i ∈ (F).erased, 2 * (a₀ * q₀) ≤
      ((Reports.legal (G.neighborFinset i) (fun v => some (finColor q x v))).card : ℝ))
    (hn : ∀ i ∈ (F).erased, ∀ v ∈ l.toFinset, v ∉ (F).past i →
      tests ((F).report i) v ≠ .forbid (finColor q c v)) :
    RecordedTests G h f d j D H b n k₀ u (α).val (β).val T l c a₀ q₀ := by
  have hm := (lifted_mass_ne G h f d j D H b n k₀ ((E).symm u)).1
  have horig : ∀ k, (A).original k = (A).graph.neighborFinset k := fun _ => rfl
  have hd := actual_tree_disjoint G h f d j D H b n k₀ hdeg e s u hs
  have htest (i : V) (hi : i ∈ (F).erased) (v : V) (hv : v ∈ T) (t : Bool) :
      (tests ((F).report i) v).check (some ((M).endpoint e t v)) = true :=
    (A).path_test d j r horig hm _ (actual_endpoint_mem G h f d j D H b n k₀ hdeg e s u hs t)
      i hi v (disjoint_left.mp hd hv)
  refine ⟨hf, ?_, ?_, hn⟩
  · intro i hi v hv hp z
    rcases mem_union.mp hv with hvt | hvb
    · intro ht
      have ha := htest i hi v hvt s
      have hb' := htest i hi v hvt (!s)
      simp only [ht, Erasure.Test.check, decide_eq_true_eq, Option.some.injEq] at ha hb'
      exact (mem_filter.mp hvt).2 (ha.trans hb'.symm)
    · rw [hb] at hvb
      have he := actual_boundary_erased G h f d j D H b n k₀ hdeg e s u hs hvb
      exact (A).erased_not_require d j r horig hm i hi v he hp z
  · intro i hi v hv _
    have ha := htest i hi v hv (!s)
    have he (a : Fin q) : finOf q a.val = a := Fin.ext (finOf_val a.isLt)
    rw [(M).endpoint_pairFlip e s, pairFlip_of_mem hv] at ha
    rw [he,he,actual_source_on G h f d j D H b n k₀ hdeg e s u hs (disjoint_left.mp hd hv)]
    intro ht
    simp [ht, Erasure.Test.check] at ha

end Endpoint.History.Frame
end
