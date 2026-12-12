import Endpoint.External.RouteApplication
import Endpoint.TerminalPrices
import Endpoint.TerminalActual

/-! # Cost of meeting routes on the accepted experiment -/

open Finset ColoringFiveQuarters Endpoint.Routing Endpoint.External Endpoint.External.Route
open scoped Classical
noncomputable section

namespace Endpoint

universe u

variable {W H : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}
  {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀}

theorem TerminalEdges.meeting_terminal (E : TerminalEdges t)
    (h : E.IncidenceBound ((Fintype.card W : ℝ) * q))
    (hdeg : ∀ v, G.degree v + 2 ≤ q) (hhi : q ≤ 2 * Fintype.card W)
    (good : Fin E.count → Fin t.lifts → Bool)
    (P : BlockPartition G q)
    {pathCount length d m : ℕ}
    (weight : Fin pathCount → ℝ) (hw : ∀ i, 0 ≤ weight i) (src dst : Fin pathCount → Fin t.lifts)
    (g : Fin pathCount → Fin E.count)
    (D : Fin pathCount → MeetingData P) (owner : W → Fin P.blocks) (b₀ : Fin P.blocks)
    (hD : ∀ i, MeetingHyp (D i) owner) (hN : ∀ i, (D i).routeLen ≤ length)
    (hsrc : ∀ i, (t.joint.base (src i)).val = (D i).x)
    (hdst : ∀ i, (t.joint.base (dst i)).val = (D i).dagger)
    (hpair : ∀ i, (D i).a < q ∧ (D i).b < q) (mark : Fin pathCount → Fin m)
    (treeOf : Fin t.lifts → Fin q × Fin q × Fin m → Finset W) {l : ℕ}
    (htree : ∀ i, (D i).T = treeOf (dst i) (meetingTag D hpair mark i))
    (hTl : ∀ i, (D i).T.card ≤ l)
    (hident : ∀ i i', dst i' = dst i → mark i' = mark i → (D i').a = (D i).a →
      (D i').b = (D i).b → (D i').x = (D i).x → g i' = g i ∧ src i' = src i)
    (bad : Finset ↥(Ω G (unifList q)))
    {M K a : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : 0 < a) (hq : 0 < q)
    (hn : (E.lifts h good).Normalized
      (pathsOfMeetings P t.joint f length weight hw src dst D owner b₀ hD hN hsrc hdst) g)
    (hs : ∀ i, (E.lifts h good).source (g i) (src i) ≠ 0)
    (hd : ∀ i, t.outcome (dst i) = E.finish (g i) (!(E.lifts h good).side (g i)))
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    (hbad : ∀ e b u, t.outcome u = E.finish e b → good e u = false →
      t.joint.base u ∈ bad)
    (hlike : ∀ i, t.joint.joint (src i) ≤ K * t.joint.joint (dst i))
    (hdraw : ∀ i,
      ∑ i' ∈ univ.filter (fun i' => dst i' = dst i ∧ g i' = g i ∧ src i' = src i), weight i' ≤
          (2 / (a * q)) ^ ((D i).clearList.toFinset).card)
    (hv : ∀ x, ((E.lifts h good).routed
      (pathsOfMeetings P t.joint f length weight hw src dst D owner b₀ hD hN hsrc hdst) g).visits x ≤
        M * (1 / (Ω G (unifList q)).card))
    {R : ℕ} {r : ℝ}
    (hM' : M ≤ ((Fintype.card W : ℝ)+1)^R)
    (hK' : K ≤ ((Fintype.card W : ℝ)+1)^R)
    (hLen : (length : ℝ) ≤ ((Fintype.card W : ℝ)+1)^R)
    (hm : (m : ℝ) ≤ ((Fintype.card W : ℝ)+1)^R)
    (hl : (l : ℝ) ≤ r * Real.log ((Fintype.card W : ℝ)+1))
    (htail : (∑ x ∈ bad, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
      1 / ((Fintype.card W : ℝ)+1)^(d+6)) :
    Nonempty (TerminalData G q f p k₀ d (TerminalPrices.A.{u} R r a)) := by
  obtain ⟨hfirst, hlast, henergy, hloss, herror⟩ := TerminalPrices.bounds.{u}
    Fintype.card_pos hhi ha hM hK hM' hK' hLen hm hl htail
  exact ⟨ofMeetings E h good P hdeg (ordinary_tree_bound W G q hdeg)
    weight hw src dst g D owner b₀ hD hN hsrc hdst hpair mark treeOf htree hTl hident
    bad hM (by positivity) hK ha hq hn hs hd hμ hbad hlike hdraw hv
    hfirst hlast henergy hloss herror⟩

end Endpoint
