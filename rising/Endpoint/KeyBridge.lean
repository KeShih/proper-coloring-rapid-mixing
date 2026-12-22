import Endpoint.KeyRecovery
import Endpoint.KeyMember
import Endpoint.KeyFactor
import Endpoint.KeyFactorProd
import Endpoint.External.RouteVisitsFactor

/-! # The record and both halves of the comparison -/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}


variable {E : Explorer G q} {K : Constants} {j : W} {L : ℕ} {y : W → ℕ}

local notation "Sof" s => setupOf E K.af j (Prod.fst s) (Prod.fst (Prod.snd s)) (Prod.snd (Prod.snd s))

/-- Every realised record lies in the box. -/
theorem keyOf_mem (hR : Regime E K L) (hj : j ∈ E.core) {src : Finset (Source W)}
    {s : Source W} (hs : s ∈ src) (hok : SrcOK E K j L s) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (second : Bool)
    (hy : if second then (Sof s).nB ≤ τ ∧ (Sof s).secondAt l τ = y else ((Sof s).at' l τ).1 = y) :
    keyOf E K.af j s l τ second ∈ keyBox E y K.af (src.image Prod.fst) j := by
  exact keyOf_mem_verified hR hj hs hok hl second hy

/-- The label factors of a first-half visit are dominated by the record weight. -/
theorem factor_first (hR : Regime E K L) (hj : j ∈ E.core) {s : Source W}
    (hok : SrcOK E K j L s) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) :
    factorProd (fun _ => factor G q ⌊K.af * q⌋₊) (labelList (Sof s).label (Sof s).init l) ≤
      keyWeight E ⌊K.af * q⌋₊ ((Sof s).at' l τ).1 (keyOf E K.af j s l τ false) := by
  exact Endpoint.External.RouteVisitsFactor.factor_first hR hj hok hl

/-- The label factors of a second-half visit are dominated by the record weight. -/
theorem factor_second (hR : Regime E K L) (hj : j ∈ E.core) {s : Source W}
    (hok : SrcOK E K j L s) {τ : ℕ} {l : List (State W)}
    (hl : l ∈ (Sof s).chain.runs 0 τ (Sof s).init) (hτ : (Sof s).nB ≤ τ) :
    factorProd (fun _ => factor G q ⌊K.af * q⌋₊) (labelList (Sof s).label (Sof s).init l) ≤
      keyWeight E ⌊K.af * q⌋₊ ((Sof s).secondAt l τ) (keyOf E K.af j s l τ true) := by
  exact Endpoint.External.RouteVisitsFactor.factor_second hR hj hok hl hτ

end Endpoint.External.RouteVisits
