import Endpoint.External.RouteJointTransport
import Endpoint.External.RouteApplication

/-! # The likelihood ratio at the level of the joint law

The joint mass of a lift `(h, X)` is `μ(X) π(h | X)`. The order and pin
probabilities and the uniform mass `μ` are common to the two lifts `(h, X)`
and `(h, X†)`; only the report likelihood of the history depends on the
colouring. `HistoryFactor` records this factorisation for one pair of lifts,
with the report data of the history and the conditions of `route:ratio`.
Under it the joint mass at `X` is at most `exp(M/a₀)` times the joint mass at
`X†` (`hlike_of_factor`), which is the hypothesis `hlike` of `ofMeetings`.
-/

open Finset ColoringFiveQuarters Endpoint.ReportLaw

namespace Endpoint.External.Route

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- The factorisation of the joint law of two lifts through the report
likelihood of their common history, with the conditions of `route:ratio`. -/
structure HistoryFactor (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ) [NeZero q] {U : Type*}
    (joint : U → ℝ) (u u' : U) (a b : ℕ) (T : Finset W) (l : List W) (c x : W → ℕ)
    (a₀ q₀ : ℝ) where
  S : Finset W
  past : W → Finset W
  virtual : W → W → Option (Fin q)
  report : W → Index W (Fin q)
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  src : joint u = κ * Routing.likelihood G S past virtual report (finColor q x)
  dst : joint u' = κ * Routing.likelihood G S past virtual report
    (finColor q (opposite a b T l c x))
  spare : ∀ i ∈ S, G.degree i < Fintype.card (Fin q)
  floor : ∀ i ∈ S, 2 * (a₀ * q₀) ≤
    ((Reports.legal (G.neighborFinset i) (fun v => some (finColor q x v))).card : ℝ)
  cap : ∀ i ∈ S, ((G.neighborFinset i ∩ past i).card : ℝ) ≤ a₀ * q₀
  pos : ∀ i ∈ S, ∀ v ∈ T ∪ l.toFinset, v ∉ past i → ∀ e, tests (report i) v ≠ .require e
  negT : ∀ i ∈ S, ∀ v ∈ T, v ∉ past i →
    tests (report i) v ≠ .forbid (Equiv.swap (finOf q a) (finOf q b) (finColor q x v))
  negB : ∀ i ∈ S, ∀ v ∈ l.toFinset, v ∉ past i → tests (report i) v ≠ .forbid (finColor q c v)

/-- `hlike` from the factorisation and `route:ratio`. -/
theorem hlike_of_factor {q : ℕ} [NeZero q] {U : Type*} {joint : U → ℝ} {u u' : U} {a b : ℕ}
    {T : Finset W} {l : List W} {c x : W → ℕ} {a₀ q₀ M : ℝ}
    (h : OppositeInput G (unifList q) a b T l c x)
    (F : HistoryFactor G q joint u u' a b T l c x a₀ q₀) (ha : 0 < a₀) (hq : 0 < q₀)
    (hdeg : ∀ i, (G.degree i : ℝ) ≤ q₀) (hM : (T.card : ℝ) + l.length ≤ M) :
    joint u ≤ Real.exp (M / a₀) * joint u' := by
  have hr := route_ratio_nat h F.S F.past F.virtual F.report ha hq hdeg F.spare F.floor F.cap
    F.pos F.negT F.negB hM
  rw [F.src, F.dst]
  calc F.κ * Routing.likelihood G F.S F.past F.virtual F.report (finColor q x)
      ≤ F.κ * (Routing.likelihood G F.S F.past F.virtual F.report
          (finColor q (opposite a b T l c x)) * Real.exp (M / a₀)) :=
        mul_le_mul_of_nonneg_left hr F.κ_nonneg
    _ = Real.exp (M / a₀) * (F.κ * Routing.likelihood G F.S F.past F.virtual F.report
          (finColor q (opposite a b T l c x))) := by ring

/-- `hlike` for a family of meeting routes. -/
theorem hlike_of_factors {q : ℕ} [NeZero q] {P : BlockPartition G q} {ι U : Type*}
    {joint : U → ℝ} {src dst : ι → U} {D : ι → MeetingData P} {owner : W → Fin P.blocks}
    (hD : ∀ i, MeetingHyp (D i) owner) {a₀ q₀ M : ℝ}
    (F : ∀ i, HistoryFactor G q joint (src i) (dst i) (D i).a (D i).b (D i).T (D i).clearList
      (D i).clearColor (D i).x a₀ q₀)
    (ha : 0 < a₀) (hq : 0 < q₀) (hdeg : ∀ i, (G.degree i : ℝ) ≤ q₀)
    (hM : ∀ i, ((D i).T.card : ℝ) + (D i).clearList.length ≤ M) (i : ι) :
    joint (src i) ≤ Real.exp (M / a₀) * joint (dst i) :=
  hlike_of_factor (hD i).opp (F i) ha hq hdeg (hM i)

end Endpoint.External.Route
