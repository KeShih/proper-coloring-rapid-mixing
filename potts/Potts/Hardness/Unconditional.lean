import Potts.Hardness.Ports.Main
import Potts.Hardness.Complexity
import Potts.HardSamp.Decoder
import Potts.HardSamp.Color

/-! # Hardness below the threshold, with the port estimate discharged

The port estimate (P2), `Potts.Hardness.PortEstimateClaim`, is proved in
`Potts/Hardness/Ports/` (`Potts.Hardness.Ports.portEstimateClaim`). Substituting it into
the conditional reductions gives the statements below for every `q, Δ ≥ 3` and
`0 ≤ B < 1` with `q < (1 - B) Δ`.

What remains outside the formal statements:
* (P1) NP-hardness of the bounded-degree MaxCut gap promise problem, an external
  complexity-theoretic theorem (documented in `Potts/Hardness/Complexity.lean`, never
  stated as an axiom); the Lean theorems are the gap-preserving reductions themselves.
* Polynomial-time computability of the reduction maps (their output sizes are bounded
  formally, `≤ C · m` vertices).
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

/-- The port estimate holds in the whole below-threshold range. -/
theorem portEstimate_of_below {q Δ : ℕ} {B : ℝ} (hq : 3 ≤ q) (hΔ : 3 ≤ Δ) (hB0 : 0 ≤ B)
    (hB1 : B < 1) (hqΔ : (q : ℝ) < (1 - B) * Δ) : PortEstimate q Δ B :=
  Ports.portEstimateClaim q Δ B hq hΔ hB0 hB1 hqΔ

/-- **Approximate counting is MaxCut-gap hard below the threshold.** For `q, Δ ≥ 3`,
`0 ≤ B < 1`, `q < (1 - B) Δ`: a gap-preserving reduction from bounded-degree MaxCut to
approximating the Potts partition function within `e^{η n}` on simple triangle-free
`Δ`-regular graphs, decided by the rational threshold `Ẑ > U^N V^m`. -/
theorem maxCut_gap_reduction_below {q Δ : ℕ} {B : ℝ}
    (hq : 3 ≤ q) (hΔ : 3 ≤ Δ) (hB0 : 0 ≤ B) (hB1 : B < 1) (hqΔ : (q : ℝ) < (1 - B) * Δ)
    (d₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (R : ReductionData q Δ B) (C : ℕ) (η : ℝ) (U V : ℚ), 0 < η ∧ 0 < U ∧ 0 < V ∧
      ∀ {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W),
        (∀ w, D.degree w ≤ d₀) → (∀ w, 0 < D.degree w) → 0 < #D.edgeFinset →
        (R.graph D).CliqueFree 3 ∧ (R.graph D).IsRegularOfDegree Δ ∧
        Fintype.card (LVert D R.z' × Fin R.F.g) = R.N D * R.F.g ∧
        R.N D * R.F.g ≤ C * #D.edgeFinset ∧
        ∀ Zhat : ℝ,
          Real.exp (-(η * (R.N D * R.F.g))) * pottsZ q B (R.graph D) ≤ Zhat →
          Zhat ≤ Real.exp (η * (R.N D * R.F.g)) * pottsZ q B (R.graph D) →
          ((b * #D.edgeFinset ≤ maxCut D →
              (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset < Zhat) ∧
            (maxCut D ≤ a * #D.edgeFinset →
              Zhat ≤ (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset)) :=
  maxCut_gap_reduction_of_claim Ports.portEstimateClaim hq hΔ hB0 hB1 hqΔ d₀ hab

/-- The same reduction as a map between promise problems (`Complexity.lean`). -/
theorem gapMaxCut_to_pottsThreshold_below {q Δ : ℕ} {B : ℝ}
    (hq : 3 ≤ q) (hΔ : 3 ≤ Δ) (hB0 : 0 ≤ B) (hB1 : B < 1) (hqΔ : (q : ℝ) < (1 - B) * Δ)
    (d₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (R : ReductionData q Δ B) (C : ℕ) (η : ℝ) (U V : ℚ), 0 < η ∧ 0 < U ∧ 0 < V ∧
      ∀ {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W), MaxCutInput d₀ D →
        (R.graph D).CliqueFree 3 ∧ (R.graph D).IsRegularOfDegree Δ ∧
        Fintype.card (LVert D R.z' × Fin R.F.g) ≤ C * #D.edgeFinset ∧
        (MaxCutYes d₀ b D → ∀ Zhat, IsApprox q B η (R.graph D) Zhat →
          (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset < Zhat) ∧
        (MaxCutNo d₀ a D → ∀ Zhat, IsApprox q B η (R.graph D) Zhat →
          ¬ (U : ℝ) ^ R.N D * (V : ℝ) ^ #D.edgeFinset < Zhat) :=
  gapMaxCut_to_pottsThreshold (portEstimate_of_below hq hΔ hB0 hB1 hqΔ) (by omega) hB0 hB1 d₀ hab

open Samp in
/-- **Sampling is MaxCut-gap hard below the threshold.** Same range and the same
construction as the counting theorems, with its own parameters `R`: on the simple
triangle-free `Δ`-regular instances `R.graph D` (properly 3-colourable, by
`ReductionData.graph_colorable_three` with the returned degree bound), every sample law
within total variation `1/4` of the Gibbs law makes a fixed decoder accept YES instances
with probability `≥ 5/8`, and NO instances are accepted by no sample law at all. -/
theorem gapMaxCut_to_sampler_below {q Δ : ℕ} {B : ℝ}
    (hq : 3 ≤ q) (hΔ : 3 ≤ Δ) (hB0 : 0 ≤ B) (hB1 : B < 1) (hqΔ : (q : ℝ) < (1 - B) * Δ)
    (d₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ (R : ReductionData q Δ B) (T : Selector R.P B) (c : ℚ),
      a < c ∧ (c : ℝ) < b ∧
      ∀ {W : Type} [Fintype W] [LinearOrder W] (D : SimpleGraph W),
        (∀ w, D.degree w ≤ d₀) → (∀ w, 0 < D.degree w) → 0 < #D.edgeFinset →
        (∀ v, ldeg (lends D R.z' R.k R.w₁ R.w₂ R.w₃) v ≤ R.M) ∧
        (R.graph D).CliqueFree 3 ∧ (R.graph D).IsRegularOfDegree Δ ∧
        Fintype.card (LVert D R.z' × Fin R.F.g) ≤ ((R.z' + 4) * R.F.g) * #D.edgeFinset ∧
        Decodes R T a b c D ∧
        ((maxCut D : ℝ) ≤ a * #D.edgeFinset →
          ∀ p : (LVert D R.z' × Fin R.F.g → Fin q) → ℝ,
            (∑ j ∈ accepts D c, push p (physicalDecoder R T D) j) = 0) :=
  gapMaxCut_to_sampler_strong (portEstimate_of_below hq hΔ hB0 hB1 hqΔ) (by omega) hB0 hB1 d₀
    hab

end

end Potts.Hardness
