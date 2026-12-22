import Endpoint.External.RouteProbabilitySetup
import Endpoint.RouteTerminal

/-! # From routes at individual active lifts to a common family

The destination lift depends on the opposite coloring and the oriented edge.
This choice is shared across all runs that produce the same coloring, even if
their donor vectors or their compression histories differ.
-/

open Finset ColoringFiveQuarters Endpoint.Routing Endpoint.External Endpoint.External.Route
  Endpoint.External.RouteModel
open scoped Classical
noncomputable section

namespace Endpoint.TerminalEdges

universe u

variable {W H : Type u} [Fintype W] [LinearOrder W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}
  {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} (E : TerminalEdges t)
  {J : ℝ} (h : E.IncidenceBound J) (good : Fin E.count → Fin t.lifts → Bool)
  {P : BlockPartition G q}

local notation "L" => (E.lifts h good)

theorem active_outcome {e : Fin E.count} {u : Fin t.lifts} (hu : (L).source e u ≠ 0) :
    t.outcome u = E.finish e ((L).side e) ∧ good e u = true := by
  constructor
  · by_contra hn
    apply hu
    simp only [EdgeLifts.source, EdgeLifts.kept, lifts, liftMass] at hn ⊢
    simp only [if_neg hn, ite_self, mul_zero]
  · by_contra hn
    apply hu
    have hfalse : (E.lifts h good).good e u = false := Bool.eq_false_iff.mpr hn
    simp [EdgeLifts.source, EdgeLifts.kept, hfalse]

def oppositeLift (e : Fin E.count) (u : Fin t.lifts) (y : W → ℕ) : Fin t.lifts :=
  if hy : ∃ v : Fin t.lifts, (t.joint.base v).val = y ∧
      t.outcome v = E.finish e (!(L).side e) then hy.choose else u

theorem oppositeLift_spec (e : Fin E.count) (u : Fin t.lifts) (y : W → ℕ)
    (hy : ∃ v : Fin t.lifts, (t.joint.base v).val = y ∧
      t.outcome v = E.finish e (!(L).side e)) :
    (t.joint.base (E.oppositeLift h good e u y)).val = y ∧
      t.outcome (E.oppositeLift h good e u y) = E.finish e (!(L).side e) := by
  rw [oppositeLift, dif_pos hy]
  exact hy.choose_spec

structure LocalRoute (A : ℕ) (b₀ : Fin P.blocks) (e : Fin E.count) (u : Fin t.lifts)
    (S : Setup P) : Prop where
  valid : S.Valid
  numeric : S.Numeric A
  donors : ∀ l ∈ S.chain.runs 0 S.tD S.init, S.DonorInputs (S.at' l S.tD).1
  base : S.X = (t.joint.base u).val
  lift : ∀ l ∈ S.chain.runs 0 S.len S.init, ∃ v : Fin t.lifts,
    (t.joint.base v).val = (S.toMeeting l b₀).dagger ∧
      t.outcome v = E.finish e (!(L).side e)

end Endpoint.TerminalEdges
