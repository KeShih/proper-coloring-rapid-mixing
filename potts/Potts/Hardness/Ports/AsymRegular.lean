import Potts.Hardness.Ports.AsymTerminal
import Potts.Hardness.Ports.AsymRegularAux3

/-! # Layer (ii), §4: the port estimate under the regular tilt (02 (4)-(5))

Statement moved verbatim from the original `Asymptotic.lean`.

Proof: `AsymRegular.regular_port_estimate_of_diag` (`AsymRegularAux*.lean`) reduces the
statement to the diagonal instances `s = t` of `deficient_terminal_ratios` (02 (3), black
box) and the repeated-endpoint bound `AsymRegular.prob_repeatedEnds_le`. Phases are labeled
by the intact table both in `gibbsPhase` and in `defMass`, so the identities
`p_G(s) Z_G = Σ_τ w(τ) Z_H a_H(s,τ)` and `W_H(τ) = Σ_s Z_H a_H(s,τ)` are exact. -/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-- **(4)–(5) of 02 under the regular tilt** (PORTS §4): with the regular `Z_G²`-tilt and
an unconditioned uniform tuple of `m` stubs, the tuple satisfies `D_m` and
`W_H(τ)/Z_G = Σ_s p_G(s) c_s^{-m} r_s(τ) + o(1)` for all `τ`, with probability tending to
one. Content: 02 (3) ⇒ `Ê (a_H - p_H r_s)² = o(1)`; (4) `R = Z_G/Z_H ≥ min_s c_s^m - o(1)`;
the change of tilt with likelihood ratio `≤ 8 / b_m²`; joint conditioning
(`card_not_distinctEnds_le`); relabeling phases by `G` (density `w/R ≤ 2/b_m`). -/
theorem regular_port_estimate (h : ParamRange q d B) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if PortGood (phases h) B ε σ e then 0 else cfgZ q B σ ^ 2) /
      (((n : ℝ) * (d + 1)) ^ m * tilt2 q B (fun _ : Cfg n (d + 1) => True))) atTop (𝓝 0) :=
  AsymRegular.regular_port_estimate_of_diag h m ε hε fun s τ τ' =>
    deficient_terminal_ratios h m s s τ τ'

end

end Potts.Hardness.Ports
