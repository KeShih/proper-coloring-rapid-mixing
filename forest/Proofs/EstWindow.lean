import Proofs.EstLambda
import Proofs.EstGood

/-!
# Est: the deterministic half of Proposition 11.3 (`count:assemble`)

`window_good`: if `z` lies within relative accuracy `η/8` of `Z_{R,λ} = blankZ s`, then
`|correction · z - Z| ≤ η · Z`.  Inputs: (eq:separate) (`EstSepBound`), the product over parts
(`EstSeparate.pfOn_parts`), Lemma 11.2 (`EstFailed`), Lemma 11.3 (`EstLambda.blankZ_bounds`,
given the fill bound `FillBound s`), and `EstAssemble.assemble_real`.

`output_window_degenerate`: in the branch `h·Q = 0` the estimator returns
`correction · λ^h = correction · Z_{R,λ}` exactly, so its error is within `η·Z` on every tape.

`estimator_relative_of_batches`: Proposition 11.3's probability bound for `s.output`, reduced to
the per-batch estimate on the window `[(1 - η/8) Z_{R,λ}, (1 + η/8) Z_{R,λ}]`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator Forest.Bit

/-- The fill bound of Lemma 11.3, as a predicate (proved in `EstFill`). -/
def FillBound (s : Estimator.Setup) : Prop :=
  ∀ U : Finset (Fin s.g.n), ∀ v ∈ U, ∀ z : Fin s.g.n → ℕ,
    (∃ c ∈ s.g.L v, c ∉ (nbV s.hardEdges U v).image z) →
    ∃ c ∈ s.g.L v, c ∉ (nbV s.hardEdges U v).image z ∧
      s.θ / 2 ≤ ∏ e ∈ onSet s.g.activeEdges U, if e.1 = v ∨ e.2 = v then
        sep_w s e (Function.update z v c e.1) (Function.update z v c e.2) else 1

theorem hard_beta_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) {e : Fin s.g.n × Fin s.g.n}
    (he : e ∈ s.hardEdges) : 0 ≤ s.g.β e.1 e.2 :=
  beta_nonneg_of_active hvalid.1 (hard_subset_active he)

theorem hardZ_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) (C : Finset (Fin s.g.n)) :
    0 ≤ hardZ s C := by
  unfold hardZ pfOn
  refine Finset.sum_nonneg (fun x _ => Finset.prod_nonneg (fun e he => ?_))
  dsimp only
  split_ifs
  · exact hard_beta_nonneg s hvalid ((pf_mem_onSet _ C e).mp he).1
  · exact zero_le_one

theorem correction_nonneg' (s : Estimator.Setup) (hvalid : s.g.valid) : 0 ≤ s.correction :=
  Finset.prod_nonneg (fun C _ => mul_nonneg (Nat.cast_nonneg _) (sumFactors_nonneg s hvalid.1 C))

/-- `∑_C S_C ≤ mθ`: the failed components use disjoint sets of hard edges, each below `θ`. -/
theorem sum_failed_sumFactors_le (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) :
    ∑ C ∈ s.failed, s.sumFactors C ≤ (s.g.activeEdges.card : ℚ) * s.θ := by
  have hdisj : (↑s.failed : Set (Finset (Fin s.g.n))).PairwiseDisjoint
      (fun C => onSet s.hardEdges C) := by
    intro C hC D hD hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e heC heD
    have h1 := ((pf_mem_onSet _ C e).mp heC).2.1
    have h2 := ((pf_mem_onSet _ D e).mp heD).2.1
    have hCc := (Finset.mem_filter.mp (Finset.mem_coe.mp hC)).1
    have hDc := (Finset.mem_filter.mp (Finset.mem_coe.mp hD)).1
    exact Finset.disjoint_left.mp (components_disjoint s hCc hDc hne) h1 h2
  have hsub : s.failed.biUnion (fun C => onSet s.hardEdges C) ⊆ s.hardEdges := by
    intro e he
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
    exact ((pf_mem_onSet _ C e).mp heC).1
  have hθ : 0 < s.θ := theta_pos s hη0
  calc ∑ C ∈ s.failed, s.sumFactors C
      = ∑ e ∈ s.failed.biUnion (fun C => onSet s.hardEdges C), s.g.β e.1 e.2 := by
        rw [Finset.sum_biUnion hdisj]
        rfl
    _ ≤ ∑ e ∈ s.hardEdges, s.g.β e.1 e.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun e he _ => hard_beta_nonneg s hvalid he)
    _ ≤ ∑ _e ∈ s.hardEdges, s.θ :=
        Finset.sum_le_sum (fun e he => le_of_lt (Finset.mem_filter.mp he).2)
    _ = (s.hardEdges.card : ℚ) * s.θ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s.g.activeEdges.card : ℚ) * s.θ := by
        refine mul_le_mul_of_nonneg_right ?_ hθ.le
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- `∏_C exp((|C|-1) S_C) ≤ exp(η/64)`. -/
theorem prod_exp_failed_le (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) :
    ∏ C ∈ s.failed, Real.exp (((C.card : ℝ) - 1) * (s.sumFactors C : ℝ))
      ≤ Real.exp ((s.η : ℝ) / 64) := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hle : ∀ C ∈ s.failed, ((C.card : ℝ) - 1) * (s.sumFactors C : ℝ)
      ≤ (s.g.n : ℝ) * (s.sumFactors C : ℝ) := by
    intro C _
    have hS : (0 : ℝ) ≤ (s.sumFactors C : ℝ) := by exact_mod_cast sumFactors_nonneg s hvalid.1 C
    have hCn : (C.card : ℝ) ≤ s.g.n := by
      have h := Finset.card_le_univ C
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    exact mul_le_mul_of_nonneg_right (by linarith) hS
  have hsum : (∑ C ∈ s.failed, (s.sumFactors C : ℝ)) ≤ (s.g.activeEdges.card : ℝ) * (s.θ : ℝ) := by
    have := sum_failed_sumFactors_le s hvalid hη0
    exact_mod_cast this
  have hnm : (s.g.n : ℝ) * ((s.g.activeEdges.card : ℝ) * (s.θ : ℝ)) ≤ (s.η : ℝ) / 64 := by
    have := n_m_theta_le s hη0
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ s.g.n := Nat.cast_nonneg _
  calc ∑ C ∈ s.failed, ((C.card : ℝ) - 1) * (s.sumFactors C : ℝ)
      ≤ ∑ C ∈ s.failed, (s.g.n : ℝ) * (s.sumFactors C : ℝ) := Finset.sum_le_sum hle
    _ = (s.g.n : ℝ) * ∑ C ∈ s.failed, (s.sumFactors C : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (s.g.n : ℝ) * ((s.g.activeEdges.card : ℝ) * (s.θ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum hn0
    _ ≤ (s.η : ℝ) / 64 := hnm

/-- **The window of Proposition 11.3.** -/
theorem window_good (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η) (hη1 : s.η < 1)
    (hfill : FillBound s) (z : ℚ)
    (hzlo : (1 - s.η / 8) * blankZ s ≤ z) (hzhi : z ≤ (1 + s.η / 8) * blankZ s) :
    |s.correction * z - s.g.Z| ≤ s.η * s.g.Z := by
  set Z' := pfOn s.g.L s.g.activeEdges (sep_w s) Finset.univ with hZ'def
  set ZR := pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder with hZRdef
  set PC := ∏ C ∈ s.failed, hardZ s C with hPCdef
  -- (eq:separate)
  have hZ'0 : 0 ≤ Z' := bs_pfOn_nonneg s hvalid _
  have hsepL : (1 - s.η / 32) * Z' ≤ s.g.Z := by
    have h1 := separate_lower s hvalid hη0 hη1
    have h2 := two_m_theta_le s hη0
    have h3 : (1 - s.η / 32) * Z' ≤ (1 - 2 * (s.g.activeEdges.card : ℚ) * s.θ) * Z' :=
      mul_le_mul_of_nonneg_right (by linarith) hZ'0
    exact h3.trans h1
  have hsepU : s.g.Z ≤ Z' := separate_upper s hvalid
  -- the product over parts
  have hparts : Z' = ZR * PC := by
    have h := pfOn_parts s hvalid hη0 hη1
    have hw : (fun (e : Fin s.g.n × Fin s.g.n) (a b : ℕ) =>
        if a = b then s.target e.1 e.2 else 1) = sep_w s := rfl
    rw [hw] at h
    rw [hZ'def, h, hZRdef, hPCdef]
    congr 1
    exact Finset.prod_congr rfl (fun C hC => pfOn_failed_eq_hardZ s hvalid hη0 hη1 hC)
  -- Lemma 11.2
  have hPlo : s.correction ≤ PC := by
    unfold Estimator.Setup.correction
    exact Finset.prod_le_prod
      (fun C _ => mul_nonneg (Nat.cast_nonneg _) (sumFactors_nonneg s hvalid.1 C))
      (fun C hC => failed_lower s hvalid hη0 hη1 hC)
  have hPhi : (PC : ℝ) ≤ (s.correction : ℝ)
      * ∏ C ∈ s.failed, Real.exp (((C.card : ℝ) - 1) * (s.sumFactors C : ℝ)) := by
    rw [hPCdef]
    unfold Estimator.Setup.correction
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun C _ => ?_) (fun C hC => ?_)
    · exact_mod_cast hardZ_nonneg s hvalid C
    · exact failed_upper s hvalid hη0 hη1 hC
  -- Lemma 11.3
  obtain ⟨hRlo, hRhi⟩ := blankZ_bounds s hvalid hη0 hη1 hfill
  have hR0 : 0 ≤ ZR := bs_pfOn_nonneg s hvalid _
  -- assemble in ℝ
  have hηR0 : (0 : ℝ) < (s.η : ℝ) := by exact_mod_cast hη0
  have hηR1 : (s.η : ℝ) < 1 := by exact_mod_cast hη1
  have key := assemble_real (Z := (s.g.Z : ℝ)) (Z' := (Z' : ℝ)) (ZR := (ZR : ℝ))
    (Zl := (blankZ s : ℝ)) (PC := (PC : ℝ)) (P := (s.correction : ℝ))
    (E := ∏ C ∈ s.failed, Real.exp (((C.card : ℝ) - 1) * (s.sumFactors C : ℝ)))
    (z := (z : ℝ)) hηR0 hηR1
    (by exact_mod_cast hsepL) (by exact_mod_cast hsepU)
    (by rw [hparts]; push_cast; ring)
    (by exact_mod_cast correction_nonneg' s hvalid) (by exact_mod_cast hPlo) hPhi
    (prod_exp_failed_le s hvalid hη0)
    (by exact_mod_cast hR0) (by exact_mod_cast hRlo) hRhi
    (by exact_mod_cast hzlo) (by exact_mod_cast hzhi)
  exact_mod_cast key

/-! ## The degenerate branch `h·Q = 0` -/

theorem blankZ_of_degenerate (s : Estimator.Setup) (hdeg : s.h * s.g.Q = 0) :
    blankZ s = s.blankWeight ^ s.h := by
  rw [blankZ_eq_sum]
  rcases Nat.mul_eq_zero.mp hdeg with hh | hQ
  · have hR : s.remainder = ∅ := Finset.card_eq_zero.mp hh
    rw [hR, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      Finset.sdiff_self, pf_pfOn_empty, mul_one]
    unfold Estimator.Setup.h
    rw [hR, Finset.card_empty, pow_zero]
  · have hL : ∀ i, s.g.L i = ∅ := by
      intro i
      have hQ' : (Finset.univ.biUnion s.g.L).card = 0 := hQ
      have hempty := Finset.card_eq_zero.mp hQ'
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have : a ∈ Finset.univ.biUnion s.g.L :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩
      rw [hempty] at this
      exact Finset.notMem_empty a this
    rw [Finset.sum_eq_single s.remainder]
    · rw [Finset.sdiff_self, pf_pfOn_empty, mul_one]
      rfl
    · intro B hB hne
      have hsub : B ⊆ s.remainder := Finset.mem_powerset.mp hB
      obtain ⟨i, hi⟩ : (s.remainder \ B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp h))
      have hzero : pfOn s.g.L s.g.activeEdges (sep_w s) (s.remainder \ B) = 0 := by
        unfold pfOn
        have hemp : Fintype.piFinset (fun k => if k ∈ s.remainder \ B then s.g.L k
            else ({0} : Finset ℕ)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have h := Fintype.mem_piFinset.mp hx i
          rw [if_pos hi, hL i] at h
          exact Finset.notMem_empty _ h
        rw [hemp, Finset.sum_empty]
      rw [hzero, mul_zero]
    · intro h
      exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h

theorem blankZ_nonneg (s : Estimator.Setup) (hvalid : s.g.valid) : 0 ≤ blankZ s := by
  rw [blankZ_eq_sum]
  exact Finset.sum_nonneg (fun B _ => mul_nonneg (pow_nonneg (bs_blankWeight_nonneg s) _)
    (bs_pfOn_nonneg s hvalid _))

/-- In the branch `h·Q = 0` the output is `correction · Z_{R,λ}`, within `η·Z` on every tape. -/
theorem output_window_degenerate (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (hfill : FillBound s) (hz : ¬ s.zeroCase) (hdeg : s.h * s.g.Q = 0)
    (w : Bits) : |s.output w - s.g.Z| ≤ s.η * s.g.Z := by
  have hout : s.output w = s.correction * blankZ s := by
    unfold Estimator.Setup.output
    rw [if_neg hz, if_pos hdeg, blankZ_of_degenerate s hdeg]
  rw [hout]
  have hB := blankZ_nonneg s hvalid
  refine window_good s hvalid hη0 hη1 hfill _ ?_ ?_
  · nlinarith
  · nlinarith

/-- **Proposition 11.3, reduced to the per-batch estimate.** -/
theorem estimator_relative_of_batches (s : Estimator.Setup) (hvalid : s.g.valid)
    (hη0 : 0 < s.η) (hη1 : s.η < 1) (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1) (hfill : FillBound s)
    (hbatch : ¬ (s.zeroCase ∨ s.h * s.g.Q = 0) → ∀ _i : Fin (2 * s.halfBatches + 1),
      chance (fun v : Tape s.cap =>
        ¬ ((1 - s.η / 8) * blankZ s ≤ s.batchValue (List.ofFn v) ∧
            s.batchValue (List.ofFn v) ≤ (1 + s.η / 8) * blankZ s)) ≤ 1 / 4) :
    1 - (s.δ : ℝ) ≤ chance (fun u : Tape s.tapeLength =>
      |s.output (List.ofFn u) - s.g.Z| ≤ s.η * s.g.Z) := by
  by_cases hzc : s.zeroCase
  · exact chance_relative_of_zeroCase s hvalid.1 hδ0 hzc
  by_cases hdeg : s.h * s.g.Q = 0
  · exact chance_relative_of_degenerate s hδ0 (Or.inr hdeg)
      (output_window_degenerate s hvalid hη0 hη1 hfill hzc hdeg)
  have hnd : ¬ (s.zeroCase ∨ s.h * s.g.Q = 0) := fun h => h.elim hzc hdeg
  exact chance_relative_of_window s hδ0 hδ1 hnd _ _
    (fun z hlo hhi => window_good s hvalid hη0 hη1 hfill z hlo hhi) (hbatch hnd)

end Forest.Est
