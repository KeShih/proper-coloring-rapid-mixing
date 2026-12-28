import AllResults
import Targets
import Proofs.Binary
import Proofs.C1
import Proofs.Colorings
import Proofs.Entropy
import Proofs.Estimator
import Proofs.J
import Proofs.K
import Proofs.LastStep
import Proofs.Lower
import Proofs.Nonlinear
import Proofs.Scores

/-! Additional proof obligations in the main paper. The imported archive has
its own axiom report in `AllResults`. Only the declarations below are added
to that report. Importing the companion statements in `Targets` proves none
of them. -/

set_option autoImplicit false
namespace Forest.Solutions

/-- The four additional obligations collected in `Forest.MainText`. -/
theorem mainText : Forest.MainText := ⟨nonlinear, estimator, entropyRate, lower⟩

example : Forest.BinaryCount := binary
example : Forest.SharpCount := sharp
example : Forest.J := j
example : Forest.K := k
example : Forest.WeightedPerturbations := c1

end Forest.Solutions

#print axioms Forest.Solutions.nonlinear_general
#print axioms Forest.Solutions.nonlinear_product
#print axioms Forest.Solutions.nonlinear
#print axioms Forest.Est.estimator_correct
#print axioms Forest.Solutions.estimator
#print axioms Forest.Solutions.sharp
#print axioms Forest.Solutions.binary
#print axioms Forest.estimate_pad
#print axioms Forest.ordinary_card
#print axioms Forest.Solutions.theoremC
#print axioms Forest.Solutions.entropyRate
#print axioms Forest.Solutions.lower
#print axioms Forest.Solutions.j_zero
#print axioms Forest.Solutions.j_positive
#print axioms Forest.Solutions.j
#print axioms Forest.RR.criterion
#print axioms Forest.Solutions.c1
#print axioms Forest.Solutions.k
#print axioms Forest.Solutions.mainText
#print axioms Forest.Score.Reports.energy
#print axioms Forest.Score.Reports.score_equation
#print axioms Forest.LastStep.Marks.obstruction
#print axioms Forest.LastStep.no_slow_sequence
