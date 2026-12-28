import Proofs.EstPartial
import Proofs.EstPos

/-!
# Est: the output's exact zero test (the `exactZeros` clause, tape by tape)

Combining the converse zero test of `Proofs/EstZeroConv.lean`, the positivity
of `Proofs/EstPos.lean` and the positive partial counts of
`Proofs/EstPartial.lean`:

`0 ≤ output w` and `output w = 0 ↔ g.Z = 0`, on **every** tape `w`,

which is exactly what `Forest.estimate … exactZeros = true` asks of the value
reported by the machine, once the machine is known to report `output w`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable (s : Estimator.Setup)

/-- Outside `zeroCase` the output is positive; the sample count is discharged
by splitting on the degenerate branch of `output`. -/
theorem output_pos_of_valid (hv : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (hnz : ¬ s.zeroCase) (w : Bit.Bits) : 0 < s.output w := by
  have hpc := partialCount_pos_of_failed s hv hη0 hη1
  by_cases hQ : s.h * s.g.Q = 0
  · unfold Estimator.Setup.output
    rw [if_neg hnz, if_pos hQ]
    exact mul_pos (correction_pos s hv.1 hnz hpc) (pow_pos (blankWeight_pos s hη0) s.h)
  · have hh : 1 ≤ s.h := Nat.pos_of_ne_zero (fun h => hQ (by simp [h]))
    exact output_pos s hv.1 hη0 (one_le_J s hh hη0) hnz hpc w

/-- **The exact zero test of the reported value.**  On every tape, the output
vanishes exactly when the partition function does. -/
theorem output_eq_zero_iff (hv : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (w : Bit.Bits) : s.output w = 0 ↔ s.g.Z = 0 := by
  constructor
  · intro h
    by_contra hZ
    have hnz : ¬ s.zeroCase := fun hz => hZ (zeroCase_imp_Z_zero hv.1 hz)
    exact absurd h (ne_of_gt (output_pos_of_valid s hv hη0 hη1 hnz w))
  · intro h
    have hz := Z_zero_imp_zeroCase s hv hη0 hη1 h
    unfold Estimator.Setup.output
    rw [if_pos hz]

/-- The whole value-level clause of `Forest.estimate` with `exactZeros = true`,
for one tape: nonnegative, and zero exactly when `Z` is zero. -/
theorem output_nonneg_and_zero_iff (hv : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (w : Bit.Bits) : 0 ≤ s.output w ∧ (s.output w = 0 ↔ s.g.Z = 0) :=
  ⟨output_nonneg s hv.1 hη0 w, output_eq_zero_iff s hv hη0 hη1 w⟩

end Forest.Est
