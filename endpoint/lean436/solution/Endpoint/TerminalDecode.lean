import Endpoint.TerminalDecodeEdge
import Endpoint.TerminalReplace
import Endpoint.External.RouteConcrete

/-! # Marked route reconstruction for terminal tree edges -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Routing
open scoped Classical
noncomputable section

namespace Endpoint.TerminalForest.Model

universe u

variable {V H : Type u} [Fintype V] [LinearOrder V] [Fintype H]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {f : (V → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} (M : Model t)


open Endpoint.External Endpoint.External.Route Endpoint.External.RouteModel

variable {J : ℝ} {h : M.edges.IncidenceBound J}
  {good : Fin M.edges.count → Fin t.lifts → Bool} {P : BlockPartition G q}
  (F : RouteFamily M.edges h good P)

local notation "L" => (M.edges.lifts h good)

/-- The route setup uses the tree and the ordered colors of the positive source. -/
def Aligned : Prop :=
  ∀ e u, (L).source e u ≠ 0 →
    (F.setup e u).a = (M.first e ((L).side e)).val ∧
    (F.setup e u).b = (M.second e ((L).side e)).val ∧
    (F.setup e u).T = M.tree e ((L).side e)

def routeMark (i : Fin F.count) : Fin (Fintype.card (V × Bool)) :=
  M.mark (F.edge i) ((L).side (F.edge i))

theorem routePair (ha : M.Aligned F) (i : Fin F.count) :
    (F.meet i).a < q ∧ (F.meet i).b < q := by
  obtain ⟨ha,hb,_⟩ := ha _ _ (F.active i).1
  exact ⟨ha.trans_lt (Fin.isLt _), hb.trans_lt (Fin.isLt _)⟩

theorem routeTree (ha : M.Aligned F) (i : Fin F.count) :
    (F.meet i).T = M.treeOf (F.dst i) (meetingTag F.meet (M.routePair F ha) (M.routeMark F) i) := by
  obtain ⟨h₁,_,h₂⟩ := ha _ _ (F.active i).1
  exact h₂.trans (M.treeOf_eq _ (F.outcome i) rfl (Fin.ext h₁.symm))

theorem sourceOutcome (i : Fin F.count) :
    t.outcome (F.src i) = M.edges.finish (F.edge i) ((L).side (F.edge i)) := by
  by_contra hn
  exact (F.active i).1 (by
    simp only [EdgeLifts.source, EdgeLifts.kept, TerminalEdges.lifts,
      TerminalEdges.liftMass] at hn ⊢
    simp only [if_neg hn, ite_self, mul_zero])

theorem routeIdent (ha : M.Aligned F)
    (hu : ∀ {u v : Fin t.lifts}, t.joint.base u = t.joint.base v →
      t.history u = t.history v → u = v)
    (i i' : Fin F.count) (hd : F.dst i' = F.dst i) (hm : M.routeMark F i' = M.routeMark F i)
    (h₁ : (F.meet i').a = (F.meet i).a) (_h₂ : (F.meet i').b = (F.meet i).b)
    (hx : (F.meet i').x = (F.meet i).x) :
    F.edge i' = F.edge i ∧ F.src i' = F.src i := by
  have hdst := (F.outcome i').symm.trans ((congrArg t.outcome hd).trans (F.outcome i))
  have hi := (ha _ _ (F.active i).1).1
  have hi' := (ha _ _ (F.active i').1).1
  have he := (M.edge_decode hdst hm (Fin.ext (hi'.symm.trans (h₁.trans hi)))).1
  refine ⟨he, hu (Subtype.ext ((F.base_src' i').trans (hx.trans (F.base_src' i).symm))) ?_⟩
  have hs := M.sourceOutcome F i'
  rw [he, ← M.sourceOutcome F i] at hs
  exact congrArg Prod.fst hs

omit [LinearOrder V] in
theorem routeMark_bound (V : Type u) [Fintype V] :
    (Fintype.card (V × Bool) : ℝ) ≤ ((Fintype.card V : ℝ) + 1)^2 := by
  rw [Fintype.card_prod, Fintype.card_bool]
  push_cast
  nlinarith [sq_nonneg (Fintype.card V : ℝ)]

end Endpoint.TerminalForest.Model
