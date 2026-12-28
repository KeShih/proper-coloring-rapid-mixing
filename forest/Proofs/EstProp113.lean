import Proofs.EstWindow
import Proofs.EstFill

/-!
# Est: Proposition 11.3, reduced to the per-batch estimate

`fillBound`: the fill bound of Lemma 11.3 holds (`EstFill.fill_half_theta`).

`estimator_relative`: for a valid instance and `0 < η, δ < 1`, if every batch lands in the window
`[(1 - η/8) Z_{R,λ}, (1 + η/8) Z_{R,λ}]` with probability at least `3/4`, then the estimator's
output has relative error at most `η` with probability at least `1 - δ`.  The remaining input is
Lemma `count:partial` for the target's batch (`hbatch`).
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit

theorem fillBound (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1) :
    FillBound s :=
  fun U _ hv z hm => fill_half_theta s hvalid hη0 hη1 U hv z hm

/-- **Proposition 11.3, given the per-batch estimate.** -/
theorem estimator_relative (s : Estimator.Setup) (hvalid : s.g.valid)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1)
    (hbatch : ¬ (s.zeroCase ∨ s.h * s.g.Q = 0) → ∀ _i : Fin (2 * s.halfBatches + 1),
      chance (fun v : Tape s.cap =>
        ¬ ((1 - s.η / 8) * blankZ s ≤ s.batchValue (List.ofFn v) ∧
            s.batchValue (List.ofFn v) ≤ (1 + s.η / 8) * blankZ s)) ≤ 1 / 4) :
    1 - (s.δ : ℝ) ≤ chance (fun u : Tape s.tapeLength =>
      |s.output (List.ofFn u) - s.g.Z| ≤ s.η * s.g.Z) :=
  estimator_relative_of_batches s hvalid hη0 hη1 hδ0 hδ1 (fillBound s hvalid hη0 hη1) hbatch

end Forest.Est
