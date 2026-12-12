import Endpoint.ActualScales
import Endpoint.External.RouteIntegrateBridge

/-! # Identifying the exploration used by the sweep and the canonical routes -/

namespace Endpoint.ActualScales

open Finset PaletteFloor External.Discovery External.RouteIntegrate
noncomputable section

variable (X : ActualScales) {a : ℝ} (s : ScheduleParams a X.ζ)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {I : Finset V}
    (hI : Joint G q X.t X.η I) (hdeg : ∀ v, G.degree v + 2 ≤ q)

/-- The order of the block alphabet agrees with the sweep, including ties. -/
def geom : Geom G q where
  D := X.data hI hdeg
  γstar := (X.setup hI hdeg).γstar
  ξ := (X.setup hI hdeg).ξ
  Q := (X.setup hI hdeg).Q
  order := univ.toList
  ζpos := X.hz
  ζle := X.hz'
  γpos := (X.setup hI hdeg).γpos
  γlt := (X.setup hI hdeg).γlt
  ξpos := (X.setup hI hdeg).ξpos
  ξlt := (X.setup hI hdeg).ξlt
  Qge := (X.setup hI hdeg).Qge
  nodup := nodup_toList _
  complete := by simp

theorem geom_matches : (X.geom hI hdeg).Matches (X.constants s) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- For admissible inputs the totalized route explorer uses the actual
color pair and exceptional set. -/
theorem geom_ex {c d : ℕ} (hcd : c ≠ d) {J : Finset V}
    (hJ : J ⊆ (X.setup hI hdeg).F.S \ (X.setup hI hdeg).F.low (X.setup hI hdeg).ζ) :
    (X.geom hI hdeg).ex c d J = (X.setup hI hdeg).explorer c d hcd J hJ := by
  have hJ' : J ⊆ (X.geom hI hdeg).D.F.S \ (X.geom hI hdeg).D.F.low (X.geom hI hdeg).D.ζ := hJ
  simp only [Geom.ex, if_neg hcd, inter_eq_left.mpr hJ']
  rfl

theorem geom_base : (X.geom hI hdeg).ex 0 1 ∅ = (X.setup hI hdeg).base :=
  X.geom_ex hI hdeg (by decide) (empty_subset _)

theorem geom_choice {c d : ℕ} (hcd : c ≠ d) {J : Finset V}
    (hJ : J ⊆ (X.setup hI hdeg).F.S \ (X.setup hI hdeg).F.low (X.setup hI hdeg).ζ)
    (hk : J.card ≤ s.k₀) :
    Choice ((X.geom hI hdeg).ex c d J) (X.constants s) := by
  rw [X.geom_ex hI hdeg hcd hJ]
  exact (X.setup hI hdeg).choice (X.choice s hI hdeg) hcd hJ hk

end
end Endpoint.ActualScales
