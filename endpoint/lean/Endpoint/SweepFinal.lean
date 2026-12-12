import Endpoint.SweepFinalCore
import Endpoint.SweepBad

/-! # From uniform terminal comparisons to the endpoint theorem -/

namespace Endpoint

universe u

theorem endpoint_of_terminal_scales (hterm : TerminalScales.{u}) : Statement.{u} :=
  endpoint_of_sweep Sweep.bad_estimate hterm

end Endpoint
