import Targets.Estimator
import Proofs.EstMBatch
import Proofs.EstMOutput
import Proofs.EstMachine
import Proofs.EstSampleTV

/-! The bit machine for the estimator of Section 11.

Proposition 11.4. One fixed program runs the specified estimator `Setup.output` on every full
random tape:

* `countInput_zeroTest` (`Proofs/EstMZero.lean`) decides `Z = 0` exactly on the bit machine;
* `mOneBatch` (`Proofs/EstMBatch.lean`) computes one batch on lists, reading the same coins as
  `Setup.oneBatch` (`mOneBatch_run`), in polynomial time (`mOneBatch_ptd`);
* `machine_of_oneBatch` (`Proofs/EstMOutput.lean`) adds the batch values, the median and the
  output, and gives the exact run equation for a fixed program and budget;
* `estimator114_of_program` (`Proofs/EstMachine.lean`) supplies the tape budget and the
  `sharpLimit` bound;
* `estimator_correct` (`Proofs/EstSampleTV.lean`) is Proposition 11.3 for the same estimator. -/
set_option autoImplicit false
noncomputable section
namespace Forest.Solutions

theorem estimator : Forest.Estimator114 := by
  obtain ⟨M, B, h⟩ := Forest.Est.machine_of_oneBatch Forest.Est.mOneBatch
    Forest.Est.mOneBatch_ptd (fun s hvalid hη hδ w => Forest.Est.mOneBatch_run s hvalid hη hδ w)
  exact Forest.Est.estimator114_of_program Forest.Est.countInput_zeroTest M B h
    (fun g hg η δ hη hδ => Forest.Est.estimator_correct ⟨g, η, δ⟩ hg hη.1 hη.2 hδ.1 hδ.2)

theorem sharp : Forest.SharpCount := estimator.toSharp

end Forest.Solutions
