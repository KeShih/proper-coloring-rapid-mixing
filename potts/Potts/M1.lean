import Potts.Toggle.Main
import Potts.Forest.FC
import Potts.Model.Averaged
import Potts.Model.Gap
import Potts.Prob.Poincare
import Potts.Mixing.EdgeProjection

/-! # Milestone M1: the shared analytic core

* M1a: the retained-current edge toggle `Potts.toggle` (`2D + C⁺ ≤ C⁻`).
* M1b: the signed forest curvature on one hard instance `Potts.fc`, the averaged
  effective-spare curvature `Potts.averaged_curvature`, the gap inequality at arbitrary
  positive masses `Potts.averaged_gap`, and the Poincaré inequality `Potts.poincare_of_gap`.
* Also: the edge projection estimate `Potts.edge_projection` used by critical mixing.
-/
