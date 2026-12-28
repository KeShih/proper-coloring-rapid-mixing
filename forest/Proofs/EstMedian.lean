import Proofs.EstSign
import Proofs.EstDraw

/-!
# Est: nonnegativity of `median` and `output`

Propagating `siteSum > 0` through the monadic pipeline
(`meanRatio → oneBatch → batchValue → median`) gives `0 ≤ output w` for every
tape, which is the nonnegativity half of target (2) `output_sign`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

variable (s : Estimator.Setup)

/-- Any value produced by `meanRatio` is a nonnegative average of site-sum
ratios. -/
theorem meanRatio_run_nonneg (hf : s.g.factors) (hη : 0 < s.η)
    (v : Fin s.g.n) (j : ℕ) {w : Bit.Bits} {q : ℚ} {w' : Bit.Bits}
    (h : (s.meanRatio v j).run w = some (q, w')) : 0 ≤ q := by
  unfold Estimator.Setup.meanRatio at h
  obtain ⟨ys, w2, hys, hpure⟩ := bind_run_some _ _ h
  have hq : q = ys.sum / (s.J : ℚ) := pure_run_some hpure
  have hall : ∀ y ∈ ys, (0 : ℚ) ≤ y := by
    refine mapM_run_forall _ (fun b => (0 : ℚ) ≤ b) ?_ (List.range s.J) w ys w2 hys
    intro a w0 b w1 hb
    obtain ⟨x, w2', _, hpx⟩ := bind_run_some _ _ hb
    rw [pure_run_some hpx]
    exact div_nonneg (le_of_lt (siteSum_pos s hf hη v (j+1) x))
      (le_of_lt (siteSum_pos s hf hη v j x))
  rw [hq]
  exact div_nonneg (List.sum_nonneg hall) (by positivity)

/-- Any value produced by `oneBatch` is nonnegative. -/
theorem oneBatch_run_nonneg (hf : s.g.factors) (hη : 0 < s.η)
    {w : Bit.Bits} {z : ℚ} {w' : Bit.Bits}
    (h : s.oneBatch.run w = some (z, w')) : 0 ≤ z := by
  unfold Estimator.Setup.oneBatch at h
  simp only at h
  obtain ⟨bySite, w2, hsite, hpure⟩ := bind_run_some _ _ h
  have hz : z = (∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ)) * bySite.prod :=
    pure_run_some hpure
  have hz0 : 0 ≤ ∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ) := by
    apply Finset.prod_nonneg
    intro i _
    exact add_nonneg (by positivity) (le_of_lt (blankWeight_pos s hη))
  have hall : ∀ y ∈ bySite, (0 : ℚ) ≤ y := by
    refine mapM_run_forall _ (fun b => (0 : ℚ) ≤ b) ?_
      (s.remainder.sort (· ≤ ·)) w bySite w2 hsite
    intro a w0 b w1 hb
    obtain ⟨byStage, w2', hstage, hpst⟩ := bind_run_some _ _ hb
    rw [pure_run_some hpst]
    apply List.prod_nonneg
    refine mapM_run_forall _ (fun c => (0 : ℚ) ≤ c) ?_
      (List.range s.k) w0 byStage w2' hstage
    intro a2 w0' b2 w1' hb2
    exact meanRatio_run_nonneg s hf hη a a2 hb2
  rw [hz]
  exact mul_nonneg hz0 (List.prod_nonneg hall)

/-- Every batch value is nonnegative. -/
theorem batchValue_nonneg (hf : s.g.factors) (hη : 0 < s.η) (w : Bit.Bits) :
    0 ≤ s.batchValue w := by
  unfold Estimator.Setup.batchValue
  cases hb : s.oneBatch.run (w.take s.cap) with
  | none => exact zero_le_one
  | some p =>
    obtain ⟨z, w'⟩ := p
    exact oneBatch_run_nonneg s hf hη hb

/-- The median of nonnegative batch values is nonnegative. -/
theorem median_nonneg (hf : s.g.factors) (hη : 0 < s.η) (w : Bit.Bits) :
    0 ≤ s.median w := by
  simp only [Estimator.Setup.median]
  have hall : ∀ x ∈ (List.range (2 * s.halfBatches + 1)).map
      (fun i => s.batchValue (w.drop (i * s.cap))), (0 : ℚ) ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact batchValue_nonneg s hf hη _
  cases hm : ((((List.range (2 * s.halfBatches + 1)).map
      (fun i => s.batchValue (w.drop (i * s.cap)))).mergeSort
        (fun a b => decide (a ≤ b)))[s.halfBatches]?) with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    refine hall v ?_
    have hmem := List.mem_of_getElem? hm
    exact (List.mergeSort_perm _ _).mem_iff.mp hmem

/-- **Nonnegativity half of target (2).**  Every output is nonnegative. -/
theorem output_nonneg (hf : s.g.factors) (hη : 0 < s.η) (w : Bit.Bits) :
    0 ≤ s.output w := by
  unfold Estimator.Setup.output
  split_ifs with hz hQ
  · exact le_refl 0
  · exact mul_nonneg (correction_nonneg s hf)
      (pow_nonneg (le_of_lt (blankWeight_pos s hη)) s.h)
  · exact mul_nonneg (correction_nonneg s hf) (median_nonneg s hf hη w)

end Forest.Est
