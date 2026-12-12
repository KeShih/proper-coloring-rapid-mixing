import Endpoint.ActualGeom
import Endpoint.External.RouteIntegrateBad
import Endpoint.KeyData

/-! # Route parameters for every admissible tag -/

namespace Endpoint.ActualScales
open Finset PaletteFloor External.Discovery External.RouteIntegrate
open External.RouteVisits (Regime)
open External.RouteExplore (Small)

variable (X : ActualScales) {a : ℝ} (s : ScheduleParams a X.ζ)
    {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {I : Finset V}
    (hI : Joint G q X.t X.η I) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    {L : ℕ} (hq : 10000 ≤ q) (hsmall : Small (X.constants s) q L)

include hq hsmall in
/-- A reference explorer for uniform constants when the tag set is empty. -/
theorem regime_base : Regime ((X.geom hI hdeg).ex 0 1 ∅) (X.constants s) L := by
  rw [X.geom_base hI hdeg]
  exact ⟨X.choice s hI hdeg, (show 0 < q by omega), (show 1 < q by omega), X.hηsmall,
    hq, hsmall⟩

include hq hsmall in
theorem regime_ex {c d : ℕ} (hcd : c ≠ d) (hc : c < q) (hd : d < q) {J : Finset V}
    (hJ : J ⊆ (X.setup hI hdeg).F.S \ (X.setup hI hdeg).F.low (X.setup hI hdeg).ζ)
    (hk : J.card ≤ s.k₀) :
    Regime ((X.geom hI hdeg).ex c d J) (X.constants s) L := by
  rw [X.geom_ex hI hdeg hcd hJ]
  exact ⟨(X.setup hI hdeg).choice (X.choice s hI hdeg) hcd hJ hk, hc, hd,
    X.hηsmall, hq, hsmall⟩

include hq hsmall in
theorem regime_tag {t : Tag V} (ht : t ∈ tags (X.geom hI hdeg) (X.constants s).k0) :
    Regime ((X.geom hI hdeg).exT t) (X.constants s) L := by
  simp only [tags, mem_product, mem_filter, mem_range, mem_powerset] at ht
  obtain ⟨⟨⟨hc, hd⟩, hcd⟩, _, hJ, hk⟩ := ht
  exact X.regime_ex s hI hdeg hq hsmall hcd hc hd hJ hk

end Endpoint.ActualScales
