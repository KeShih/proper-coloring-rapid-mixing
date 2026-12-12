import Endpoint.RecordCriterionSource
import Endpoint.RecordCriterionSum
import Endpoint.OrientedPrices
import Endpoint.External.RouteCongestionReduce
import Endpoint.SweepFinal

/-! # The endpoint theorem from one bound on the sum of route records

The hypothesis concerns the records of canonical setups at a single time
and a fixed proper coloring. All dependence on the exploration cutoff is
exponential, so a logarithmic cutoff gives a polynomial visit bound.
-/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.History Endpoint.History.Frame
  Endpoint.PaletteFloor Endpoint.External Endpoint.External.RouteModel
  Endpoint.External.RouteExplore Endpoint.Sweep
open scoped Classical
noncomputable section

namespace Endpoint

universe u

namespace ActualScales

variable (Y : ActualScales) {a : ℝ} (p : ScheduleParams a Y.ζ)

/-- The exponent and exponential rate may depend on the schedule, but are
uniform over the graph, the cutoff, the terminal experiment and the visit. -/
def RecordEstimate (D : ℕ) (C : ℝ) : Prop :=
  ∀ (V : Type u) [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) [NeZero q]
    (hdeg : ∀ v, G.degree v + 2 ≤ q), 10000 ≤ q → q ≤ 2 * Fintype.card V →
    ∀ (I : Finset V) (hI : Joint G q Y.t Y.η I) (l : ℕ),
    let K := Y.constants p
    let P := Y.setup hI hdeg
    0 < l → Small K q l →
    ∀ {H : Type u} {f : (V → ℕ) → ℝ} {pr : RevealProfile H}
      {k : ℕ} {t : TerminalLaw G q f pr k} {E : TerminalEdges t}
      {h : E.IncidenceBound ((Fintype.card V : ℝ) * q)}
      {good : Fin E.count → Fin t.lifts → Bool} (F : RouteFamily E h good P.F.routePartition),
      F.A = ⌊a*q⌋₊ → F.b₀ = P.F.baseBlock →
      (∀ e u, (E.lifts h good).source e u ≠ 0 →
        RecordedSource P K l (t.joint.base u).val (F.setup e u)) →
      ∀ (x : ↥(Ω G (unifList q))) (τ : ℕ), τ ≤ 4 * Fintype.card V + 1 →
        F.recordSum τ x.val ≤ ((Fintype.card V : ℝ) + 1)^D * Real.exp (C * l)

private theorem record_high_eq {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {I : Finset V}
    (hI : Joint G q Y.t Y.η I) (hdeg : ∀ v, G.degree v + 2 ≤ q) :
    candidates (q := q) G (Geometry.leftover G q Y.t Y.η I) Y.ζ =
      (Y.setup hI hdeg).F.S \ (Y.setup hI hdeg).F.low (Y.setup hI hdeg).ζ := by
  let P := Y.setup hI hdeg
  change (P.F.S.filter fun i => P.ζ * q ≤ (Fine.degIn G P.F.S i : ℝ)) =
    P.F.S \ (P.F.S.filter fun i => (Fine.degIn G P.F.S i : ℝ) < P.ζ * q)
  ext i
  simp only [mem_sdiff,mem_filter,not_and,not_lt]
  tauto

set_option maxHeartbeats 2500000 in
theorem comparison_of_records (ha : 4*a ≤ min (Y.b * Y.t^2) (Y.η / 8000000))
    {D : ℕ} {C : ℝ} (hr : Y.RecordEstimate.{u} p D C) :
    TerminalComparison.{u} p Y.t Y.η := by
  intro d
  obtain ⟨m₀,J,hMJ⟩ := Y.discovery_budget.{u} p ha d
  let K := Y.constants p
  let r := discoveryRate K Y.η d
  refine ⟨TerminalPrices.A.{u} (VisitPrices.R D C r K.C4 a) r (a/2),m₀,J,?_⟩
  intro V _ dec
  let ord : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V)
    (Fintype.equivFin V).injective
  have heq : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro _ G _ q hdeg hlo hhi I hI f _ hnorm he
  obtain ⟨hq,hpos,hl,_,hsm,ht⟩ := hMJ V G q hdeg hlo hhi I hI
  have h : ∀ i, G.degree i < Fintype.card (Fin q) := by
    intro i
    rw [Fintype.card_fin]
    have := hdeg i
    omega
  have : NeZero q := ⟨by omega⟩
  let c : Fin q := 0
  refine ⟨c,h,?_⟩
  let P := Y.setup hI hdeg
  let l := discoveryCut K Y.η d (Fintype.card V)
  let S := leftover G q Y.t Y.η I
  let H := candidates (q := q) G S Y.ζ
  let j := Function.Embedding.subtype (· ∈ S)
  have htail := ht f hnorm he
  let n := p.steps q (Fintype.card ↥S)
  let bad := combinedBad P K l
  let M := actualModel G h f c j (a*q) H (p.p*q) n p.k₀ hdeg
  let t := actualLaw G h f c j (a*q) H (p.p*q) n p.k₀
  have hs : Small K q l := hsm
  have hc := Y.choice p hI hdeg
  have hfloor : a / 2 * q ≤ (⌊a*q⌋₊ : ℝ) := by
    have hfl : a * q ≤ 2 * (⌊a*q⌋₊ : ℝ) := (floor_spec hc hs).2
    linarith
  have hn : n ≤ Fintype.card ↥S := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (p.steps_le _ _).trans (mul_le_of_le_one_left (by positivity)
      (by linarith [p.half,p.tau_pos]))
  have hμ := actual_load G h f c j (a*q) H (p.p*q) n p.k₀ hn
  have hu := @actual_unique V ↥S _ _ _ _ q G _ h f c j (a*q) H (p.p*q) n p.k₀
  have hJ := actual_incidence G h f c j (a*q) H (p.p*q) n p.k₀ hdeg
  have hK := RecordCost.history_bound (D := D) (c := C) (C4 := K.C4) (a := a) hl
  let Q := fun (_ : Fin M.edges.count) (_ : Bool) (u : Fin t.lifts) =>
    RecordedSource P K l (t.joint.base u).val
  refine M.oriented_prices hJ hμ hu P.F.route_covers hdeg hhi p.a_pos hfloor
    (R := VisitPrices.R D C r K.C4 a) (VisitPrices.two_le_R _ _ _ _ _) hK hl bad htail
    P.F.baseBlock Q ?_ ?_
  · intro e s u he hx
    exact actual_recorded G h f c j (a*q) H (p.p*q) n p.k₀ hdeg e s u
      Y p hI he (fun i => i.property) (Y.record_high_eq hI hdeg) le_rfl le_rfl hq hs hx
  · intro F hA hb hQ x
    have hlen : ∀ e u, (M.edges.lifts hJ (M.routeGood bad)).source e u ≠ 0 →
        (F.setup e u).len ≤ 4 * Fintype.card V + 1 := by
      intro e u hu'
      have hlen' := F.length_bound e u hu'
      unfold Setup.len Setup.tR Setup.tH Setup.tD Setup.tC Setup.nB
      omega
    refine (F.visits_le_records P.F.route_covers F.length_bound (by omega)
      (by positivity) hμ hlen x).trans ?_
    exact RecordCost.visits_bound (D := D) (c := C) (C4 := K.C4) (a := a)
      (g := fun τ => F.recordSum τ x.val) Fintype.card_pos hhi hl (by positivity)
      (hr V G q hdeg hq hhi I hI l hpos hs F hA hb hQ x)

end ActualScales

/-- A uniform bound on canonical records for one choice of absolute scales. -/
def RecordBound : Prop :=
  ∃ Y : ActualScales, ∀ a : ℝ, 0 < a → 4*a ≤ min (Y.b * Y.t^2) (Y.η / 8000000) →
    ∀ p : ScheduleParams a Y.ζ, ∃ (D : ℕ) (C : ℝ), Y.RecordEstimate.{u} p D C

/-- The weighted sum of records is the only estimate assumed here. -/
theorem endpoint_of_records (hrec : RecordBound.{u}) : Statement.{u} := by
  obtain ⟨Y,hr⟩ := hrec
  apply endpoint_of_terminal_scales
  have hb := Y.h.base.threshold
  have ht := Y.ht
  have hη := Y.hη
  apply Y.terminal (a₀ := min (Y.b * Y.t^2) (Y.η / 8000000) / 4) (by positivity)
  intro a ha ha' p
  have ha₄ := (le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mp ha'
  obtain ⟨D,C,h⟩ := hr a ha ha₄ p
  exact Y.comparison_of_records p ha₄ h

end Endpoint
