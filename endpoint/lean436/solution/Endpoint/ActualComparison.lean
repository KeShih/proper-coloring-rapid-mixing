import Endpoint.RouteCriterion
import Endpoint.ActualCanonical
import Endpoint.OrientedPrices
import Endpoint.KeyVisits

/-! # The route comparison on the original experiment -/

open Finset ColoringFiveQuarters Endpoint.History Endpoint.History.Frame Endpoint.PaletteFloor
  Endpoint.External Endpoint.External.RouteIntegrate Endpoint.External.RouteVisits
  Endpoint.External.RouteExplore Endpoint.Sweep
open scoped Classical
noncomputable section

namespace Endpoint.ActualScales

universe u

variable (Y : ActualScales) {a : ℝ} (p : ScheduleParams a Y.ζ)

private theorem high_eq {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {I : Finset V}
    (hI : Joint G q Y.t Y.η I) (hdeg : ∀ v, G.degree v + 2 ≤ q) :
    candidates (q := q) G (Geometry.leftover G q Y.t Y.η I) Y.ζ =
      (Y.setup hI hdeg).F.S \ (Y.setup hI hdeg).F.low (Y.setup hI hdeg).ζ := by
  let P := Y.setup hI hdeg
  change (P.F.S.filter fun i => P.ζ * q ≤ (Fine.degIn G P.F.S i : ℝ)) =
    P.F.S \ (P.F.S.filter fun i => (Fine.degIn G P.F.S i : ℝ) < P.ζ * q)
  ext i
  simp only [mem_sdiff,mem_filter,not_and,not_lt]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

set_option maxHeartbeats 2400000 in
theorem routing : Y.RoutingBound.{u} p := by
  intro d r V _ _ _ G _ q _ hdeg hq hhi I hI l K P hl hsm f htail S H j c h
  let Γ := Y.geom hI hdeg
  let n := p.steps q (Fintype.card ↥S)
  let bad := combinedBad P K l
  let M := actualModel G h f c j (a*q) H (p.p*q) n p.k₀ hdeg
  let t := actualLaw G h f c j (a*q) H (p.p*q) n p.k₀
  have hs : Small K q l := hsm
  have hr := Y.regime_base p hI hdeg hq hs
  have hfloor : a / 2 * q ≤ (⌊a*q⌋₊ : ℝ) := by
    have hfl : a * q ≤ 2 * (⌊a*q⌋₊ : ℝ) := (floor_spec hr.choice hs).2
    linarith
  have hn : n ≤ Fintype.card ↥S := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (p.steps_le _ _).trans (mul_le_of_le_one_left (by positivity)
      (by linarith [p.half,p.tau_pos]))
  have hμ := actual_load G h f c j (a*q) H (p.p*q) n p.k₀ hn
  have hu := @actual_unique V ↥S _ _ _ _ q G _ h f c j (a*q) H (p.p*q) n p.k₀
  have hJ := actual_incidence G h f c j (a*q) H (p.p*q) n p.k₀ hdeg
  obtain ⟨hM,hK⟩ := VisitPrices.bounds (C4 := K.C4) (a := a)
    Fintype.card_pos hhi (tags_card Γ K.k0) (Mtag_le (L := l) hr.choice) hl
  let Q := fun (_ : Fin M.edges.count) (_ : Bool) (u : Fin t.lifts) =>
    MarkedSource Γ K l (t.joint.base u).val
  refine M.oriented_prices hJ hμ hu Γ.D.F.route_covers hdeg hhi p.a_pos hfloor
    (R := Y.routePower.{u} p r) (VisitPrices.two_le_R _ _ _ _ _) hK hl bad htail
    Γ.D.F.baseBlock Q ?_ ?_
  · intro e s u he hx
    exact actual_canonical G h f c j (a*q) H (p.p*q) n p.k₀ hdeg e s u
      Y p hI he (fun i => i.property) (Y.high_eq hI hdeg) le_rfl le_rfl hq hs hx
  · intro F hA _ hQ x
    have hc : Canonical Γ F K l := ⟨hA,hQ⟩
    refine (route_visits hc Γ.D.F.route_covers F.length_bound (by omega)
      (by positivity) hμ x).trans ?_
    exact mul_le_mul_of_nonneg_right hM (by positivity)

end Endpoint.ActualScales
