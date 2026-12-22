import Endpoint.ActualComparison
import Endpoint.MixingTime

/-! # Polynomial mixing for ordinary colorings with two spare colors -/

namespace Endpoint

universe u

/-- One exponent works simultaneously for every nonempty finite simple
graph, every palette with at least two spare colors, and every accuracy. -/
theorem polynomial_mixing : Statement.{u} := by
  obtain ⟨Y⟩ := ActualScales.nonempty
  exact Y.endpoint_of_routing fun _ _ p => Y.routing p

/-- Theorem A, with the least worst-start mixing time. -/
theorem theoremA : TheoremA.{u} :=
  theoremA_of_statement polynomial_mixing

end Endpoint
