import Endpoint.External.RouteConcrete
import Endpoint.TerminalMeeting

/-! # A graph-independent power for the run-indexed comparison -/

open Finset ColoringFiveQuarters Endpoint.Routing Endpoint.External Endpoint.External.Route
  Endpoint.External.RouteModel
open scoped Classical
noncomputable section

namespace Endpoint

universe u

variable {W H : Type u} [Fintype W] [LinearOrder W] [Nonempty W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} [NeZero q]
  {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀}

theorem route_prices {E : TerminalEdges t}
    {h : E.IncidenceBound ((Fintype.card W : ℝ) * q)}
    {good : Fin E.count → Fin t.lifts → Bool} {P : BlockPartition G q}
    (F : RouteFamily E h good P) (hc : P.Covers) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    {N d m : ℕ}
    (hN : ∀ e u, (E.lifts h good).source e u ≠ 0 →
      (F.setup e u).bList.length + 2 * ((F.setup e u).sList.length + (F.setup e u).m +
        (F.setup e u).hset.card + (F.setup e u).m') ≤ N)
    (mark : Fin F.count → Fin m) (treeOf : Fin t.lifts → Fin q × Fin q × Fin m → Finset W) {l : ℕ}
    (hpair : ∀ i, (F.meet i).a < q ∧ (F.meet i).b < q)
    (htree : ∀ i, (F.meet i).T = treeOf (F.dst i) (meetingTag F.meet hpair mark i))
    (hTl : ∀ i, (F.meet i).T.card ≤ l)
    (hident : ∀ i i', F.dst i' = F.dst i → mark i' = mark i → (F.meet i').a = (F.meet i).a →
      (F.meet i').b = (F.meet i).b → (F.meet i').x = (F.meet i).x →
        F.edge i' = F.edge i ∧ F.src i' = F.src i)
    {a₀ q₀ Mt : ℝ} (ha₀ : 0 < a₀) (hq₀ : 0 < q₀) (hdeg₀ : ∀ i, (G.degree i : ℝ) ≤ q₀)
    (hist : ∀ i, HistoryFactor G q t.joint.joint (F.src i) (F.dst i) (F.meet i).a (F.meet i).b
      (F.meet i).T (F.meet i).clearList (F.meet i).clearColor (F.meet i).x a₀ q₀)
    (hMt : ∀ i, ((F.meet i).T.card : ℝ) + (F.meet i).clearList.length ≤ Mt)
    (bad : Finset ↥(Ω G (unifList q))) {M : ℝ} (hM : 0 ≤ M) (hq : 0 < q)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (hbad : ∀ e b u, t.outcome u = E.finish e b → good e u = false → t.joint.base u ∈ bad)
    (hv : ∀ x, ((E.lifts h good).routed (F.paths hc hN) F.edge).visits x ≤
      M * (1 / (Ω G (unifList q)).card))
    {R : ℕ} {r a : ℝ} (hhi : q ≤ 2 * Fintype.card W)
    (ha : 0 < a) (hdraw : a * q ≤ F.A)
    (hM' : M ≤ ((Fintype.card W : ℝ)+1)^R)
    (hK' : Real.exp (Mt/a₀) ≤ ((Fintype.card W : ℝ)+1)^R)
    (hLen : (N : ℝ) ≤ ((Fintype.card W : ℝ)+1)^R)
    (hm : (m : ℝ) ≤ ((Fintype.card W : ℝ)+1)^R)
    (hl : (l : ℝ) ≤ r * Real.log ((Fintype.card W : ℝ)+1))
    (htail : (∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card W : ℝ)+1)^(d+6)) :
    Nonempty (TerminalData G q f p k₀ d (TerminalPrices.A.{u} R r a)) := by
  obtain ⟨hfirst, hlast, henergy, hloss, herror⟩ := TerminalPrices.bounds.{u}
    Fintype.card_pos hhi ha hM (Real.exp_pos _).le hM' hK' hLen hm hl htail
  refine ⟨ofRoutes F hc hdeg (ordinary_tree_bound W G q hdeg) hN mark treeOf hpair htree hTl
    hident ha₀ hq₀ hdeg₀ hist hMt bad hM (by positivity) hq hμ hbad hv
    hfirst ?_ henergy hloss herror⟩
  refine le_trans ?_ hlast
  have hdiv : a ≤ (F.A : ℝ) / q := (le_div_iff₀ (by positivity)).mpr hdraw
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_left (by positivity) ha hdiv)) (by positivity)

end Endpoint
