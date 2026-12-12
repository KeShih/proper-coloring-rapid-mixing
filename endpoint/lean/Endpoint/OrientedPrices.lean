import Endpoint.OrientedRoute
import Endpoint.RouteSizes
import Endpoint.RoutePrices

/-! # Terminal comparison from oriented setups off a single exceptional set -/

open Finset ColoringFiveQuarters Endpoint.Routing Endpoint.External Endpoint.External.Route
  Endpoint.External.RouteModel
open scoped Classical
noncomputable section

namespace Endpoint.TerminalForest.Model

universe u

variable {V H : Type u} [Fintype V] [LinearOrder V] [Nonempty V] [Fintype H]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} [NeZero q]
  {f : (V → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} (M : Model t)

def routeGood (bad : Finset ↥(Ω G (unifList q))) (_ : Fin M.edges.count)
    (u : Fin t.lifts) : Bool :=
  decide (t.joint.base u ∉ bad)

/-- All selected setups obey the same predicate used for the reverse visit count.
Only the visit bound is needed for the assembled route law. -/
theorem oriented_prices
    (h : M.edges.IncidenceBound ((Fintype.card V : ℝ) * q))
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (hu : ∀ {u v : Fin t.lifts}, t.joint.base u = t.joint.base v →
      t.history u = t.history v → u = v)
    {P : BlockPartition G q} (hc : P.Covers) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (hhi : q ≤ 2 * Fintype.card V)
    {A L d R : ℕ} {a B r : ℝ} (ha : 0 < a) (hdraw : a / 2 * q ≤ A)
    (hR : 2 ≤ R) (hK : Real.exp (B / a) ≤ ((Fintype.card V : ℝ) + 1) ^ R)
    (hl : (L : ℝ) ≤ r * Real.log ((Fintype.card V : ℝ) + 1))
    (bad : Finset ↥(Ω G (unifList q)))
    (htail : (∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card V : ℝ)+1)^(d+6))
    (b₀ : Fin P.blocks)
    (Q : Fin M.edges.count → Bool → Fin t.lifts → Setup P → Prop)
    (loc : ∀ e s u, t.outcome u = M.edges.finish e s → t.joint.base u ∉ bad →
      ∃ S, M.Oriented A L a B b₀ e s u S ∧ Q e s u S)
    (hv : ∀ F : RouteFamily M.edges h (M.routeGood bad) P, F.A = A → F.b₀ = b₀ →
      (∀ e u, (M.edges.lifts h (M.routeGood bad)).source e u ≠ 0 →
        Q e ((M.edges.lifts h (M.routeGood bad)).side e) u (F.setup e u)) →
      ∀ x, ((M.edges.lifts h (M.routeGood bad)).routed (F.paths hc F.length_bound) F.edge).visits x ≤
        ((Fintype.card V : ℝ) + 1)^R * (1 / (Ω G (unifList q)).card)) :
    Nonempty (TerminalData G q f p k₀ d (TerminalPrices.A.{u} R r (a / 2))) := by
  have hq := NeZero.pos q
  have hA : 0 < A := by
    exact_mod_cast (show (0 : ℝ) < a / 2 * q by positivity).trans_le hdraw
  obtain ⟨F,hF,hb,hal,hT,hsize,hist,hQ⟩ :=
    M.route_family h (M.routeGood bad) hA b₀ Q
      (fun e s u h₁ h₂ => loc e s u h₁ (of_decide_eq_true h₂))
  have hm : (Fintype.card (V × Bool) : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ R :=
    (routeMark_bound V).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hR)
  refine route_prices F hc hdeg F.length_bound (M.routeMark F) M.treeOf (M.routePair F hal)
    (M.routeTree F hal) hT (M.routeIdent F hal hu) ha (Nat.cast_pos.mpr hq)
    (fun i => Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans (hdeg i)))
    (fun i => (hist i).some) hsize bad (by positivity) hq hμ ?_ (hv F hF hb hQ)
    hhi (by positivity) (by rw [hF]; exact hdraw) le_rfl hK (route_length_pow _ _ hR)
    hm hl htail
  intro e s u _ hb'
  by_contra hn
  exact Bool.false_ne_true (hb'.symm.trans (decide_eq_true hn))

end Endpoint.TerminalForest.Model
