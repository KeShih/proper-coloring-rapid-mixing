import ColoringTriangleFree.TheoremA
import ColoringTriangleFree.PressureBound
import ColoringTriangleFree.FixedPointMain

/-!
# Sections 5-6: unconditional statements

* `pressure_bound : PressureBound` (Theorem P) is proved in `PressureBound.lean`.
* `proposition_F1`, `proposition_F2`, `proposition_F3`: Proposition F (fixed-point thresholds).
* `theorem_A_of_hcGeneral`: Theorem A from the hard-core gap `HCGeneral W` for the caps of
  Section 6 (the only remaining input; it follows from Proposition N, see `GeneralFinal.lean`
  once Proposition O is merged).
-/

open ColoringFiveQuarters

namespace ColoringTriangleFree

/-- **Proposition F(1)** for `s ∈ (0, 1)`, `Δ ≥ 1`. -/
theorem proposition_F1 {V : Type*} [Fintype V] [DecidableEq V] (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) :
    FixedPointStatement s F Δ :=
  FP.fixedPoint_statement s hs hs1 F Δ hΔ hdeg

/-- **Proposition F(2)**: `b_v - ε` is an admissible threshold at every vertex. -/
theorem proposition_F2.{u} : AdmissibleFixedPoint.{u} :=
  FP.admissibleFixedPoint_of_pressureBound pressure_bound

/-- **Proposition F(3)**: `D_v(X) - ε` is an admissible threshold at every vertex of degree `Δ`. -/
theorem proposition_F3.{u} : AdmissibleSubset.{u} :=
  FP.admissibleSubset_of_pressureBound pressure_bound

/-- **Theorem A from the hard-core gap for the caps of Section 6.**  Everything in the proof of
Theorem A except condition (HC) (i.e. except Proposition O, which uses Proposition N) is proved
unconditionally. -/
theorem theorem_A_of_hcGeneral.{u} (W : Witness) (hHC : HCGeneral.{u} W) :
    TheoremAStatement.{u} :=
  theorem_A_of_components W
    (fun _ _ _ F _ Δ hΔ hdeg => proposition_F1 sG sG_pos sG_lt_one F Δ hΔ hdeg)
    proposition_F2 proposition_F3 hHC

end ColoringTriangleFree
