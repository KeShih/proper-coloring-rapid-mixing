import Endpoint.RecordCriterion
import Endpoint.RecordApplicationSum
import Endpoint.ActualGeomRegime
import Endpoint.KeyVisits

/-! # The endpoint criterion via the weighted sum of canonical records

The total number of admissible tags costs at most `(n+1)^(k₀+6)`. One
more power absorbs the two halves of each run. The exponential rate of
the record bound depends only on the fixed scales and the schedule.
-/

open Finset ColoringFiveQuarters Endpoint.History.Frame Endpoint.PaletteFloor
  Endpoint.External Endpoint.External.RouteModel Endpoint.External.Discovery
  Endpoint.External.RouteExplore Endpoint.External.RouteIntegrate
  Endpoint.External.RouteVisits Endpoint.External.Compression
open scoped Classical
noncomputable section

namespace Endpoint

universe u

namespace ActualScales

variable (Y : ActualScales) {a : ℝ} (p : ScheduleParams a Y.ζ)

private theorem setupOf_congr {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {U U' : Explorer G q} (he : U = U')
    (af : ℝ) (v : V) (x : V → ℕ) (T : Finset V) (g : V → Finset ℕ) :
    HEq (setupOf U af v x T g) (setupOf U' af v x T g) := by
  cases he
  rfl

/-- The admissible records in the endpoint criterion give exactly the marked
source data used in the tag count. -/
theorem canonical_of_recorded_sources {V H : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {I : Finset V} (hI : Joint G q Y.t Y.η I) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    {l : ℕ} (hq : 10000 ≤ q) (hs : Small (Y.constants p) q l)
    {f : (V → ℕ) → ℝ} {pr : RevealProfile H} {k : ℕ} {t : TerminalLaw G q f pr k}
    {E : TerminalEdges t} {J : ℝ} {h : E.IncidenceBound J}
    {good : Fin E.count → Fin t.lifts → Bool}
    {F : RouteFamily E h good (Y.setup hI hdeg).F.routePartition}
    (hA : F.A = ⌊a*q⌋₊) (hsrc : ∀ e u, (E.lifts h good).source e u ≠ 0 →
      RecordedSource (Y.setup hI hdeg) (Y.constants p) l (t.joint.base u).val (F.setup e u)) :
    Canonical (Y.geom hI hdeg) F (Y.constants p) l := by
  refine ⟨hA,?_⟩
  intro e u hu
  obtain ⟨α,β,hab,J',hJ,v,T,g,hk,_,hv,hg,hT,hforbid,hR⟩ := hsrc e u hu
  let tag : Tag V := ((α.val,β.val),v,J')
  have htag : tag ∈ tags (Y.geom hI hdeg) (Y.constants p).k0 :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr α.isLt,mem_range.mpr β.isLt⟩,hab⟩,
      mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_powerset.mpr hJ,hk⟩⟩⟩
  have he : (Y.geom hI hdeg).exT tag = (Y.setup hI hdeg).explorer α.val β.val hab J' hJ :=
    Y.geom_ex hI hdeg hab hJ
  rw [← he] at hv hg hT hforbid
  refine ⟨tag,htag,T,g,Y.regime_tag p hI hdeg hq hs htag,hv,⟨hg,hT,hforbid⟩,?_⟩
  exact hR.trans (eq_of_heq (setupOf_congr he.symm _ _ _ _ _))

/-- A graph-independent exponent and rate for the canonical record sum. -/
theorem record_estimate : Y.RecordEstimate.{u} p ((Y.constants p).k0 + 7)
    (VisitPrices.tagRate releaseC.{u} (boundary Y.η Y.t) (Y.constants p).af
      (Y.constants p).C3) := by
  intro V _ _ _ G _ q _ hdeg hq hhi I hI l K P _ hs H f pr k t E h good F hA _ hsrc x τ _
  have hc := Y.canonical_of_recorded_sources p hI hdeg hq hs hA hsrc
  have hr := Y.regime_base p hI hdeg hq hs
  refine (recordSum_le hc τ x.val).trans ?_
  exact RecordCost.of_tags Fintype.card_pos hhi (tags_card (Y.geom hI hdeg) K.k0)
    (Mtag_le (L := l) hr.choice)

end ActualScales

theorem record_bound : RecordBound.{u} := by
  obtain ⟨Y⟩ := ActualScales.nonempty
  exact ⟨Y, fun _ _ _ p => ⟨_, _, Y.record_estimate p⟩⟩

theorem endpoint_via_records : Statement.{u} := endpoint_of_records record_bound

end Endpoint
