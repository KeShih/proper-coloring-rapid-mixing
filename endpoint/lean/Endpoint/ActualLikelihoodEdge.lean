import Endpoint.ActualLikelihood
import Endpoint.ActualLikelihoodProjection
import Endpoint.TerminalDecodePair

/-! # Terminal inversions on the actual recorded branch -/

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

theorem actual_source_endpoint :
    project d (schedule j r) (r).2 (finColor q x) = σ := by
  have he : (L).label u = ((M).edges.finish e s).2 := congrArg Prod.snd hs
  rw [TerminalForest.Model.endpoint, ← he]
  change _ = (Fintype.equivFin (V → Fin q)).symm
    (Fintype.equivFin (V → Fin q) (project d (schedule j r) (r).2
      ((natEquiv G h).symm ((L).joint.base u)).val))
  rw [Equiv.symm_apply_apply,as_fin_color]

omit [NeZero q] in
theorem actual_endpoint_pin (t : Bool) :
    (M).endpoint e t ∈ (A).pinSpace d j r ((Fintype.equivFin P).symm ((L).history u).2) := by
  have hh : (L).history u = (M).edges.history e := congrArg Prod.fst hs
  have he := (M).finish_mem e t
  rw [← hh] at he
  change ((M).edges.finish e t).2 ∈
    ((A).pinSpace d j r ((Fintype.equivFin P).symm ((L).history u).2)).map
      (Fintype.equivFin (V → Fin q)).toEmbedding at he
  obtain ⟨z,hz,he⟩ := mem_map.mp he
  change (Fintype.equivFin (V → Fin q)).symm ((M).edges.finish e t).2 ∈ _
  have he' : (Fintype.equivFin (V → Fin q)).symm ((M).edges.finish e t).2 = z :=
    (congrArg (Fintype.equivFin (V → Fin q)).symm he.symm).trans
      ((Fintype.equivFin (V → Fin q)).symm_apply_apply z)
  rw [he']
  exact hz

omit [NeZero q] in
theorem actual_endpoint_mem (t : Bool) :
    (M).endpoint e t ∈ ((A).endFrame d j r).space :=
  (PinLaw.mem_space.mp (actual_endpoint_pin G h f d j D H b n k₀ hdeg e s u hs t)).1

omit [NeZero q] in
theorem actual_tree_disjoint : Disjoint T (F).erased := by
  refine disjoint_left.mpr fun i hi he => ?_
  have hm := (lifted_mass_ne G h f d j D H b n k₀ ((E).symm u)).1
  have hd (t : Bool) : (M).endpoint e t i = d :=
    (A).erased_color d j r hm _ (actual_endpoint_mem G h f d j D H b n k₀ hdeg e s u hs t) i he
  exact (mem_filter.mp hi).2 ((hd s).trans (hd (!s)).symm)

theorem actual_source_on {v : V} (hv : v ∉ (F).erased) :
    finColor q x v = σ v := by
  rw [← actual_source_endpoint G h f d j D H b n k₀ hdeg e s u hs,
    (A).projected_log d j r _ v, if_neg hv]

end Endpoint.History.Frame
end
