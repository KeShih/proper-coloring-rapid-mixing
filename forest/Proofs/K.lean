import Targets.Mixing
import Proofs.RRMain
import Proofs.PertMain
import Proofs.Nonlinear

/-! Theorem K, pp. 63–65. Proposition 7.2 bounds the variance of overlapping observations,
the perturbed model satisfies the local hypotheses under every pinning (Pert*), and the
restriction criterion (RR*) gives tensorization and mixing. -/
set_option autoImplicit false
noncomputable section
namespace Forest.Solutions

theorem k : Forest.K := Forest.Pert.k_of nonlinear_general Forest.RR.criterion

end Forest.Solutions
