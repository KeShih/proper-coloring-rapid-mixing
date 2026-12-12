import Endpoint.RouteLocal
import Endpoint.External.RouteConcrete

/-! # Simultaneous assembly over the two orientations of every edge -/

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

private def unused (P : BlockPartition G q) : Setup P where
  X := fun _ => 0
  a := 0
  b := 0
  T := ∅
  bList := []
  forbid := fun _ => ∅
  sList := []
  m := 0
  isl := Fin.elim0
  m' := 0
  don := Fin.elim0
  hset := ∅
  tcap := Fin.elim0

/-- Any additional property of the active setups is retained by the family. -/
theorem assemble {A : ℕ} (hA : 0 < A) (b₀ : Fin P.blocks)
    (Q : Fin E.count → Fin t.lifts → Setup P → Prop)
    (hloc : ∀ e u, (L).source e u ≠ 0 →
      ∃ S, E.LocalRoute h good A b₀ e u S ∧ Q e u S) :
    ∃ F : RouteFamily E h good P, F.A = A ∧ F.b₀ = b₀ ∧
      ∀ e u, (L).source e u ≠ 0 → Q e u (F.setup e u) := by
  have hex (e : Fin E.count) (u : Fin t.lifts) :
      ∃ S, (L).source e u ≠ 0 → E.LocalRoute h good A b₀ e u S ∧ Q e u S := by
    by_cases hu : (L).source e u ≠ 0
    · obtain ⟨S,hS⟩ := hloc e u hu
      exact ⟨S, fun _ => hS⟩
    · exact ⟨unused P, fun h' => (hu h').elim⟩
  choose S hS using hex
  refine ⟨{
    setup := S
    dstLift := E.oppositeLift h good
    b₀ := b₀
    A := A
    A_pos := hA
    valid := fun e u hu => (hS e u hu).1.valid
    numeric := fun e u hu => (hS e u hu).1.numeric
    donors := fun e u hu => (hS e u hu).1.donors
    base_src := fun e u hu => (hS e u hu).1.base
    base_dst := fun e u hu l hl =>
      (E.oppositeLift_spec h good e u _ ((hS e u hu).1.lift l hl)).1
    outcome_dst := fun e u hu l hl =>
      (E.oppositeLift_spec h good e u _ ((hS e u hu).1.lift l hl)).2
    }, rfl, rfl, fun e u hu => (hS e u hu).2⟩

theorem same_history (F : RouteFamily E h good P) (i : Fin F.count) :
    t.history (F.dst i) = t.history (F.src i) := by
  have hd : t.history (F.dst i) = E.history (F.edge i) := congrArg Prod.fst (F.outcome i)
  have hs : t.history (F.src i) = E.history (F.edge i) :=
    congrArg Prod.fst (E.active_outcome h good (F.active i).1).1
  exact hd.trans hs.symm

end Endpoint.TerminalEdges
