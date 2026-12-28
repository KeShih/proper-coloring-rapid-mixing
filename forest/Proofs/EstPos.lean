import Proofs.EstMedian
import Proofs.EstTape2

/-!
# Est: strict positivity of the estimator output

`Proofs/EstMedian.lean` propagates `0 ≤ ·` through the monadic pipeline; here
the same propagation is carried out for `0 < ·`, which is the half of
`Forest.estimate`'s `exactZeros` clause that asks for `y = 0 → z = 0`:

* `median_pos`: every batch value, hence the median, is strictly positive
  (`siteSum` is bounded below by the blank weight, and the sample count `J` is
  at least one);
* `correction_pos`: outside `zeroCase` the correction factor is positive as
  soon as every failed component has a positive partial count;
* `output_pos`: therefore the output is positive outside `zeroCase`.

The one remaining input is `0 < partialCount C` for failed components, i.e.
that a failed hard component becomes list-colorable after deleting its least
vertex; that is a degeneracy argument about the hard graph, left to a separate
module.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- A successful `mapM` run returns as many values as it consumed. -/
theorem mapM_run_length {α β : Type} (f : α → Draw β) :
    ∀ (xs : List α) (w : Bit.Bits) (ys : List β) (w' : Bit.Bits),
      (xs.mapM f).run w = some (ys, w') → ys.length = xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro w ys w' h
    rw [List.mapM_nil, StateT.run_pure] at h
    simp at h
    simp [h.1]
  | cons a as ih =>
    intro w ys w' h
    rw [List.mapM_cons] at h
    obtain ⟨b, w2, _, hrest⟩ := bind_run_some _ _ h
    obtain ⟨bs, w3, hmas, hpure⟩ := bind_run_some _ _ hrest
    have hys := pure_run_some hpure
    rw [hys]
    simp [ih w2 bs w3 hmas]

variable (s : Estimator.Setup)

/-- Every value produced by `meanRatio` is strictly positive. -/
theorem meanRatio_run_pos (hf : s.g.factors) (hη : 0 < s.η) (hJ : 1 ≤ s.J)
    (v : Fin s.g.n) (j : ℕ) {w : Bit.Bits} {q : ℚ} {w' : Bit.Bits}
    (h : (s.meanRatio v j).run w = some (q, w')) : 0 < q := by
  unfold Estimator.Setup.meanRatio at h
  obtain ⟨ys, w2, hys, hpure⟩ := bind_run_some _ _ h
  have hq : q = ys.sum / (s.J : ℚ) := pure_run_some hpure
  have hall : ∀ y ∈ ys, (0 : ℚ) < y := by
    refine mapM_run_forall _ (fun b => (0 : ℚ) < b) ?_ (List.range s.J) w ys w2 hys
    intro a w0 b w1 hb
    obtain ⟨x, w2', _, hpx⟩ := bind_run_some _ _ hb
    rw [pure_run_some hpx]
    exact div_pos (siteSum_pos s hf hη v (j+1) x) (siteSum_pos s hf hη v j x)
  have hlen : ys.length = s.J := by
    have := mapM_run_length _ (List.range s.J) w ys w2 hys
    simpa using this
  have hne : ys ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
    omega
  have hJ0 : (0 : ℚ) < (s.J : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hJ
  rw [hq]
  exact div_pos (List.sum_pos ys hall hne) hJ0

/-- Every value produced by `oneBatch` is strictly positive. -/
theorem oneBatch_run_pos (hf : s.g.factors) (hη : 0 < s.η) (hJ : 1 ≤ s.J)
    {w : Bit.Bits} {z : ℚ} {w' : Bit.Bits}
    (h : s.oneBatch.run w = some (z, w')) : 0 < z := by
  unfold Estimator.Setup.oneBatch at h
  simp only at h
  obtain ⟨bySite, w2, hsite, hpure⟩ := bind_run_some _ _ h
  have hz : z = (∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ)) * bySite.prod :=
    pure_run_some hpure
  have hz0 : 0 < ∏ i ∈ s.remainder, ((s.g.L i).card + s.blankWeight : ℚ) := by
    apply Finset.prod_pos
    intro i _
    have : (0 : ℚ) ≤ ((s.g.L i).card : ℚ) := by positivity
    have hb := blankWeight_pos s hη
    linarith
  have hall : ∀ y ∈ bySite, (0 : ℚ) < y := by
    refine mapM_run_forall _ (fun b => (0 : ℚ) < b) ?_
      (s.remainder.sort (· ≤ ·)) w bySite w2 hsite
    intro a w0 b w1 hb
    obtain ⟨byStage, w2', hstage, hpst⟩ := bind_run_some _ _ hb
    rw [pure_run_some hpst]
    apply List.prod_pos
    refine mapM_run_forall _ (fun c => (0 : ℚ) < c) ?_
      (List.range s.k) w0 byStage w2' hstage
    intro a2 w0' b2 w1' hb2
    exact meanRatio_run_pos s hf hη hJ a a2 hb2
  rw [hz]
  exact mul_pos hz0 (List.prod_pos hall)

/-- Every batch value is strictly positive. -/
theorem batchValue_pos (hf : s.g.factors) (hη : 0 < s.η) (hJ : 1 ≤ s.J) (w : Bit.Bits) :
    0 < s.batchValue w := by
  unfold Estimator.Setup.batchValue
  cases hb : s.oneBatch.run (w.take s.cap) with
  | none => exact zero_lt_one
  | some p =>
    obtain ⟨z, w'⟩ := p
    exact oneBatch_run_pos s hf hη hJ hb

/-- The median of strictly positive batch values is strictly positive. -/
theorem median_pos (hf : s.g.factors) (hη : 0 < s.η) (hJ : 1 ≤ s.J) (w : Bit.Bits) :
    0 < s.median w := by
  simp only [Estimator.Setup.median]
  have hall : ∀ x ∈ (List.range (2 * s.halfBatches + 1)).map
      (fun i => s.batchValue (w.drop (i * s.cap))), (0 : ℚ) < x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact batchValue_pos s hf hη hJ _
  cases hm : ((((List.range (2 * s.halfBatches + 1)).map
      (fun i => s.batchValue (w.drop (i * s.cap)))).mergeSort
        (fun a b => decide (a ≤ b)))[s.halfBatches]?) with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    refine hall v ?_
    have hmem := List.mem_of_getElem? hm
    exact (List.mergeSort_perm _ _).mem_iff.mp hmem

/-- Outside `zeroCase` the correction factor is positive as soon as every
failed component has a positive partial count. -/
theorem correction_pos (hf : s.g.factors) (hnz : ¬ s.zeroCase)
    (hpc : ∀ C ∈ s.failed, 0 < s.partialCount C) : 0 < s.correction := by
  unfold Estimator.Setup.correction
  refine Finset.prod_pos ?_
  intro C hC
  refine mul_pos (by exact_mod_cast hpc C hC) ?_
  rcases lt_or_eq_of_le (sumFactors_nonneg s hf C) with hlt | heq
  · exact hlt
  · exact absurd ⟨C, hC, heq.symm⟩ hnz

/-- **Positivity half of the exact zero test.**  Outside `zeroCase` the output
is strictly positive, so a vanishing output forces `zeroCase`. -/
theorem output_pos (hf : s.g.factors) (hη : 0 < s.η) (hJ : 1 ≤ s.J)
    (hnz : ¬ s.zeroCase) (hpc : ∀ C ∈ s.failed, 0 < s.partialCount C) (w : Bit.Bits) :
    0 < s.output w := by
  unfold Estimator.Setup.output
  rw [if_neg hnz]
  refine mul_pos (correction_pos s hf hnz hpc) ?_
  by_cases hQ : s.h * s.g.Q = 0
  · rw [if_pos hQ]
    exact pow_pos (blankWeight_pos s hη) s.h
  · rw [if_neg hQ]
    exact median_pos s hf hη hJ w

/-- The same with the sample count discharged from `1 ≤ h`. -/
theorem output_pos_of_one_le_h (hf : s.g.factors) (hη : 0 < s.η) (hh : 1 ≤ s.h)
    (hnz : ¬ s.zeroCase) (hpc : ∀ C ∈ s.failed, 0 < s.partialCount C) (w : Bit.Bits) :
    0 < s.output w :=
  output_pos s hf hη (one_le_J s hh hη) hnz hpc w

/-- Contrapositive: a vanishing output on one tape forces `zeroCase`. -/
theorem zeroCase_of_output_eq_zero (hf : s.g.factors) (hη : 0 < s.η) (hJ : 1 ≤ s.J)
    (hpc : ∀ C ∈ s.failed, 0 < s.partialCount C) {w : Bit.Bits} (hw : s.output w = 0) :
    s.zeroCase := by
  by_contra hnz
  exact absurd hw (ne_of_gt (output_pos s hf hη hJ hnz hpc w))

end Forest.Est
