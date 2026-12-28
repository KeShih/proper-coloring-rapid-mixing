import Targets.Observations
import Proofs.RRMain
import Proofs.PertMain
import Proofs.Nonlinear

/-! Proposition C.1, pp. 63–65, for weighted lists and repeated observations. -/
set_option autoImplicit false
noncomputable section
namespace Forest.Solutions

theorem c1 : Forest.WeightedPerturbations :=
  Forest.Pert.c1_of nonlinear_general Forest.RR.criterion

end Forest.Solutions
