import Proofs.EstTail2
import Proofs.EstZeroTest

/-!
# Est: from a window for the median to the guarantee `estimator114_of_program` wants

`Proofs/EstTail2.lean` ends at `chance_median_good`: if each batch lands in a
window `[a,b]` except with chance at most `1/4`, the median lands in `[a,b]`
with chance at least `1 - δ`.  `Proofs/EstMachine.lean` asks for

`1 - δ ≤ chance (fun u => |output (List.ofFn u) - Z| ≤ η * Z)`.

Outside the degenerate branch the output is `correction * median`, so the two
are linked by one purely algebraic implication, `hwin` below:

`a ≤ z → z ≤ b → |correction * z - Z| ≤ η * Z`.

`chance_relative_of_window` performs the link, including the rewriting of the
tape length `tapeLength = (2 * halfBatches + 1) * cap`.  What is left of
Proposition 11.3 is exactly `hwin` — the §11 decomposition `Z ≍ Z_R ∏_C P_C S_C`
— and the per-batch estimate `hbatch`, which needs the chain analysis of §§9–11.

`chance_of_forall` handles the degenerate branches, where the tape is empty.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator
open Forest.Bit (Tape chance Bits)

/-- An event that always holds has chance one. -/
theorem chance_of_forall {b : ℕ} {P : Tape b → Prop} (h : ∀ u, P u) : chance P = 1 := by
  have hfil : (Finset.univ.filter P) = (Finset.univ : Finset (Tape b)) :=
    Finset.filter_true_of_mem (fun u _ => h u)
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  rw [chance_eq_card, hfil, card_univ_tape]
  push_cast
  exact div_self (ne_of_gt h2)

/-- Outside the degenerate branch the reported value is `correction * median`. -/
theorem output_eq_correction_mul (s : Estimator.Setup)
    (hz : ¬ (s.zeroCase ∨ s.h * s.g.Q = 0)) (w : Bits) :
    s.output w = s.correction * s.median w := by
  have hz1 : ¬ s.zeroCase := fun h => hz (Or.inl h)
  have hz2 : ¬ (s.h * s.g.Q = 0) := fun h => hz (Or.inr h)
  unfold Estimator.Setup.output
  rw [if_neg hz1, if_neg hz2]

/-- Outside the degenerate branch the tape carries exactly the batches. -/
theorem tapeLength_eq (s : Estimator.Setup) (hz : ¬ (s.zeroCase ∨ s.h * s.g.Q = 0)) :
    s.tapeLength = (2 * s.halfBatches + 1) * s.cap := by
  unfold Estimator.Setup.tapeLength
  rw [if_neg hz]

/-- **The probability clause of Proposition 11.3, reduced to one algebraic
implication and one per-batch estimate.** -/
theorem chance_relative_of_window (s : Estimator.Setup) (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1)
    (hz : ¬ (s.zeroCase ∨ s.h * s.g.Q = 0)) (a b : ℚ)
    (hwin : ∀ z : ℚ, a ≤ z → z ≤ b → |s.correction * z - s.g.Z| ≤ s.η * s.g.Z)
    (hbatch : ∀ _i : Fin (2 * s.halfBatches + 1),
      chance (fun v : Tape s.cap =>
        ¬ (a ≤ s.batchValue (List.ofFn v) ∧ s.batchValue (List.ofFn v) ≤ b)) ≤ 1 / 4) :
    1 - (s.δ : ℝ) ≤ chance (fun u : Tape s.tapeLength =>
      |s.output (List.ofFn u) - s.g.Z| ≤ s.η * s.g.Z) := by
  rw [tapeLength_eq s hz]
  refine le_trans (chance_median_good s a b hδ0 hδ1 hbatch) (chance_mono ?_)
  intro u hu
  rw [output_eq_correction_mul s hz]
  exact hwin _ hu.1 hu.2

/-- The same statement in the degenerate branch, where the tape is empty: the
single tape must then already satisfy the bound. -/
theorem chance_relative_of_degenerate (s : Estimator.Setup) (hδ0 : 0 < s.δ)
    (_hz : s.zeroCase ∨ s.h * s.g.Q = 0)
    (hval : ∀ w : Bits, |s.output w - s.g.Z| ≤ s.η * s.g.Z) :
    1 - (s.δ : ℝ) ≤ chance (fun u : Tape s.tapeLength =>
      |s.output (List.ofFn u) - s.g.Z| ≤ s.η * s.g.Z) := by
  have hδ0R : (0 : ℝ) < (s.δ : ℝ) := by exact_mod_cast hδ0
  rw [chance_of_forall (fun u => hval (List.ofFn u))]
  linarith

/-- In the `zeroCase` branch the bound is automatic, because both the output
and the partition function vanish. -/
theorem chance_relative_of_zeroCase (s : Estimator.Setup) (hf : s.g.factors) (hδ0 : 0 < s.δ)
    (hz : s.zeroCase) :
    1 - (s.δ : ℝ) ≤ chance (fun u : Tape s.tapeLength =>
      |s.output (List.ofFn u) - s.g.Z| ≤ s.η * s.g.Z) := by
  refine chance_relative_of_degenerate s hδ0 (Or.inl hz) (fun w => ?_)
  have hZ : s.g.Z = 0 := zeroCase_imp_Z_zero hf hz
  have hout : s.output w = 0 := by
    unfold Estimator.Setup.output
    rw [if_pos hz]
  rw [hout, hZ]
  simp

end Forest.Est
