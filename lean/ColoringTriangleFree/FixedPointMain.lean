import ColoringTriangleFree.FixedPointAdmissible

/-!
# Proposition F (fixed-point thresholds)

The three parts of Proposition "Fixed-point thresholds" of `sections/palette.tex`, for the
statements fixed in `GeneralSetup.lean`:

* `fixedPoint_statement`: Part (1), unconditional;
* `admissibleFixedPoint_of_pressureBound`: Part (2), conditional on Theorem P (`PressureBound`);
* `admissibleSubset_of_pressureBound`: Part (3), conditional on Theorem P.

The proofs are in `FixedPointPsi.lean` (properties of `ψ`), `FixedPointMap.lean` (Part 1) and
`FixedPointAdmissible.lean` (Parts 2 and 3).
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.FP

/-- **Proposition F(1).**  `Φ` is nondecreasing on positive vectors, maps `[s, b_max]^V` into
itself, and has a unique fixed point there.  (The hypothesis `s < 1` is not used.) -/
theorem fixedPoint_statement {V : Type*} [Fintype V] [DecidableEq V] (s : ℝ) (hs : 0 < s)
    (hs1 : s < 1) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) :
    FixedPointStatement s F Δ :=
  have _ := hs1
  fixedPoint_statement' s hs F Δ hΔ hdeg

/-- **Proposition F(2)**, conditional on Theorem P. -/
theorem admissibleFixedPoint_of_pressureBound.{u} (hP : PressureBound.{u}) :
    AdmissibleFixedPoint.{u} :=
  admissibleFixedPoint_of_pressureBound' hP

/-- **Proposition F(3)**, conditional on Theorem P. -/
theorem admissibleSubset_of_pressureBound.{u} (hP : PressureBound.{u}) : AdmissibleSubset.{u} :=
  admissibleSubset_of_pressureBound' hP

/-- **Proposition F(3), strengthened**, conditional on Theorem P: the hypothesis `deg v = Δ` of
`AdmissibleSubset` is not needed. -/
theorem admissibleSubset_anyDegree_of_pressureBound.{u} (hP : PressureBound.{u}) :
    ∀ (s ε : ℝ), 0 < s → s < 1 → 0 < ε →
      ∃ (Δ₀ : ℕ) (C₀ : ℝ), ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (F : SimpleGraph V) [DecidableRel F.Adj] (Δ q : ℕ),
        Δ₀ ≤ Δ → (∀ v, F.degree v ≤ Δ) → (1 + s) * (Δ : ℝ) ≤ (q : ℝ) →
        ∀ b : V → ℝ, IsThresholdFixedPoint s F Δ b →
          ∀ v, ∀ X : Finset V, X ⊆ F.neighborFinset v →
            Admissible F (unifList q) Δ v (subsetThreshold s F Δ b X - ε) C₀ :=
  admissibleSubset_anyDegree hP (admissibleFixedPoint_of_pressureBound' hP)

end ColoringTriangleFree.FP
