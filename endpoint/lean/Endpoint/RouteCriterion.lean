import Endpoint.SweepDiscoveryBudget
import Endpoint.SweepFinal
import Endpoint.TerminalPrices
import Endpoint.VisitPrices
import Endpoint.External.CompressionRelease

/-! # Reduction to routing outside the simultaneous exceptional set -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.History Endpoint.PaletteFloor
  Endpoint.External.Compression Endpoint.Sweep
open scoped Classical
noncomputable section

namespace Endpoint.ActualScales

universe u

variable (X : ActualScales) {a : ℝ} (s : ScheduleParams a X.ζ)

def routePower (r : ℝ) : ℕ :=
  let K := X.constants s
  VisitPrices.R K.k0 (VisitPrices.tagRate releaseC.{u} (boundary X.η X.t) K.af K.C3)
    r K.C4 a

def RoutingBound : Prop :=
  ∀ (d : ℕ) (r : ℝ) (V : Type u) [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) [NeZero q]
    (hdeg : ∀ v, G.degree v + 2 ≤ q), 10000 ≤ q → q ≤ 2 * Fintype.card V →
    ∀ (I : Finset V) (hI : Joint G q X.t X.η I) (l : ℕ),
    let K := X.constants s
    let P := X.setup hI hdeg
    (l : ℝ) ≤ r * Real.log ((Fintype.card V : ℝ)+1) →
    4 * ((3 + 129*K.C4) * l + 2) ≤ a * q →
    ∀ f : (V → ℕ) → ℝ,
      (∑ x ∈ combinedBad P K l, (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
        1 / ((Fintype.card V : ℝ)+1)^(d+6) →
    let S := leftover G q X.t X.η I
    let H := candidates (q := q) G S X.ζ
    let j := Function.Embedding.subtype (· ∈ S)
    ∀ (c : Fin q) (h : ∀ i, G.degree i < Fintype.card (Fin q)),
      Nonempty (TerminalData G q f
        ((Frame.initial G h).acceptedProfile c j (fun x => f (Fin.val ∘ x))
          (a*q) H (s.p*q) (s.steps q (Fintype.card ↥S))) s.k₀ d
            (TerminalPrices.A.{u} (X.routePower.{u} s r) r (a/2)))

theorem comparison (ha : 4*a ≤ min (X.b * X.t^2) (X.η / 8000000))
    (hroute : X.RoutingBound.{u} s) : TerminalComparison.{u} s X.t X.η := by
  intro d
  obtain ⟨M,J,hMJ⟩ := X.discovery_budget.{u} s ha d
  let r := discoveryRate (X.constants s) X.η d
  refine ⟨TerminalPrices.A.{u} (X.routePower.{u} s r) r (a/2),M,J,?_⟩
  intro V _ dec
  let ord : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V)
    (Fintype.equivFin V).injective
  have heq : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro _ G _ q hdeg hlo hhi I hI f _ hn he
  obtain ⟨hq,_,hl,_,hsmall,ht⟩ := hMJ V G q hdeg hlo hhi I hI
  have h : ∀ i, G.degree i < Fintype.card (Fin q) := by
    intro i
    rw [Fintype.card_fin]
    have := hdeg i
    omega
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨0,h,hroute d r V G q hdeg hq hhi I hI
    (discoveryCut (X.constants s) X.η d (Fintype.card V)) hl hsmall f (ht f hn he) 0 h⟩

theorem endpoint_of_routing (hr : ∀ a, 0 < a → ∀ s : ScheduleParams a X.ζ,
    X.RoutingBound.{u} s) : Statement.{u} := by
  apply endpoint_of_terminal_scales
  have hb := X.h.base.threshold
  have ht := X.ht
  have hη := X.hη
  apply X.terminal (a₀ := min (X.b * X.t^2) (X.η / 8000000) / 4) (by positivity)
  intro a ha ha' s
  exact X.comparison s ((le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mp ha') (hr a ha s)

end Endpoint.ActualScales
