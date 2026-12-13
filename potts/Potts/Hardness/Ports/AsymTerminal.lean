import Potts.Hardness.Ports.AsymDefs
import Potts.Hardness.Ports.AsymTerminalAuxFinal

/-! # Layer (ii), §3: terminal ratios of the deficient model (02 (3))

Statement moved verbatim from the original `Asymptotic.lean`.

Proof (helper files `AsymTerminalAux*.lean`): concentration of the deficient model on the
product tables (`AsymTerminal.deficient_concentration`: exact type counts, Stirling, the
two-replica gap), an exact configuration switch between terminal arrays
(`AsymTerminal.switchL_le`, `AsymTerminal.switchR_le`), single-move ratios, paths of moves
(`AsymTerminal.relT_all`), and the assembly `AsymTerminal.terminal_ratios`. -/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-- **Terminal ratios, 02 (3)** with absolute errors (PORTS §3): under the deficient
`Z_H²`-tilt with two Gibbs replicas,
`P̂{s, t, τ, τ'} = P̂{s, t} r_s(τ) r_t(τ') + o(1)`. Phases are labeled by the intact table,
which differs from the deficient one by at most `2m/(Δn)` (PORTS §4). Content: the exact
count (1) of 02, the ratio (2) of 02 at a product saddle, and the injection argument of
PORTS §3. -/
theorem deficient_terminal_ratios (h : ParamRange q d B) (m : ℕ)
    (s t : Fin (phases h).N) (τ τ' : Fin m → Fin q × Fin q) :
    Tendsto (fun n : ℕ =>
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then
          defMass (phases h) B σ e s τ * defMass (phases h) B σ e t τ' -
            (∑ τ₁ : Fin m → Fin q × Fin q, ∑ τ₂ : Fin m → Fin q × Fin q,
              defMass (phases h) B σ e s τ₁ * defMass (phases h) B σ e t τ₂) *
              ((phases h).rTerm s τ * (phases h).rTerm t τ')
        else 0) /
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if DistinctEnds σ e then defZ q B σ e ^ 2 else 0)) atTop (𝓝 0) :=
  AsymTerminal.terminal_ratios h m s t τ τ'

end

end Potts.Hardness.Ports
