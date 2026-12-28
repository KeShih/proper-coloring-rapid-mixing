import Proofs.EstFailedHigh
import Proofs.EstFailedLow

/-!
# Est: Lemma 11.2 (`count:failed`), equation (eq:first-term)

For a failed component `C` on `s` vertices,

`P_C S_C ≤ Z_C ≤ P_C S_C exp((s-1) S_C)`,

where `Z_C = hardZ s C` uses the hard edges of `C` with their original factors,
`P_C = s.partialCount C` and `S_C = s.sumFactors C`.  The exact formula for `P_C` is
`EstProduct.partialCount_prod`.  `pfOn_failed_eq_hardZ` identifies `Z_C` with the factor of
`C` in the separated partition function of `EstSeparate.pfOn_parts`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- **Lemma 11.2, lower bound.** -/
theorem failed_lower (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) :
    (s.partialCount C : ℚ) * s.sumFactors C ≤ hardZ s C :=
  partialCount_mul_sumFactors_le s hvalid hη0 hη1 hC

/-- **Lemma 11.2, upper bound.** -/
theorem failed_upper (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) {C : Finset (Fin s.g.n)} (hC : C ∈ s.failed) :
    (hardZ s C : ℝ)
      ≤ (s.partialCount C : ℝ) * (s.sumFactors C : ℝ)
          * Real.exp (((C.card : ℝ) - 1) * (s.sumFactors C : ℝ)) := by
  have h := hardZ_le_exp_sum s hvalid hη0 hη1 hC
  have hsum : ∑ e ∈ onSet s.hardEdges C,
        (s.g.β e.1 e.2 : ℝ) * ((s.proper (C.erase e.1)).card : ℝ)
      = (s.partialCount C : ℝ) * (s.sumFactors C : ℝ) := by
    unfold Estimator.Setup.sumFactors
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e he => ?_)
    obtain ⟨-, he1, -⟩ := (pf_mem_onSet _ C e).mp he
    rw [card_proper_erase_eq s hvalid hη0 hη1 hC he1]
    ring
  rw [hsum] at h
  unfold hardZ
  linarith

end Forest.Est
