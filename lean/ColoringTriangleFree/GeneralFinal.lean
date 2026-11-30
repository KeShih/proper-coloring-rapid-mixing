import ColoringTriangleFree.GeneralMain
import ColoringTriangleFree.OrderedMain

/-!
# Theorem A (general graphs)

`theorem_A`: for every witness `W` (the finite table of Section 6 with its structural
properties) for which the numerical inequality `PropN W` (Proposition N, verified by computer,
not in Lean) holds, the conclusion of Theorem A holds: there are absolute `κ > 0` and `Δ₀` such
that for every `Δ ≥ Δ₀`, every graph `G` on `n ≥ 1` vertices of maximum degree at most `Δ` and
every integer `q ≥ (2311/2000) Δ`, the heat-bath Glauber chain on proper `q`-colourings has
`gap(P) ≥ κ/n` and `t_mix(P, ε) ≤ ⌈(n/κ)((n/2) ln q + ln(1/ε))⌉`.

`PropN W` is the only hypothesis; it is never assumed as an axiom.
-/

open ColoringFiveQuarters

namespace ColoringTriangleFree

/-- **Condition (HC) for the caps of Section 6** from Proposition N (Proposition O together with
Lemmas H3, H2, H1). -/
theorem hcGeneral_of_propN.{u} (W : Witness) (hN : PropN W) : HCGeneral.{u} W :=
  OC.hcGeneral_of_propN W hN

/-- **Theorem A (general graphs)**, conditional only on the computer-checked numerical
inequality `PropN W` (Proposition N) for a witness `W`. -/
theorem theorem_A.{u} (W : Witness) (hN : PropN W) : TheoremAStatement.{u} :=
  theorem_A_of_hcGeneral W (hcGeneral_of_propN W hN)

end ColoringTriangleFree
