import Endpoint.External.IslandDecode
import Endpoint.External.IslandProper

/-! # Large inversions: routes and congestion

Every complete plan of a large inversion gives a marker route of length at
most `(2m + 1)(m + 1) + 1`. For the weighted visits to a state `y`, each
pair (inversion, plan) visiting `y` is charged to the advice recorded at a
visit; the inversion and the active choices are determined by `y` and the
advice (`decode`), the plans extending those choices carry at most their
probability (`Choice.sum_wt_prefix`), which is at most the advice bound
(`wt_prefOf_le`), and the advice bounds sum to a polynomial
(`sum_bnd_le`). Repeated visits cost at most the route length.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {q : ℕ} [Nonempty V]

theorem large_routes (hD : IslandDense G L q) (hq : islandQ ≤ q) {e : (V → ℕ) × (V → ℕ)}
    (he : e ∈ Inv G L) (hl : Large e) {π : List ℕ} (hπ : π ∈ plansOf G L q e) :
    IsRoute G L e.1 e.2 (mpathOf L e π) ∧
      (mpathOf L e π).length ≤ (2 * Fintype.card V + 1) * (Fintype.card V + 1) + 1 := by
  obtain ⟨hR, -⟩ := plan_good hD hq he hl hπ
  set R := roundsOf L e π with hRdef
  have hB : ∀ v ∈ clsB e, e.1 v = nameB e := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  have hA : ∀ r ∈ R, ∀ v ∈ r.grp, e.1 v = nameA e := by
    intro r hr v hv
    exact (Finset.mem_filter.mp (hR.sub r hr hv)).2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold mpathOf
    rw [mpath_head, St_zero _ _ _ _ _ hB hA]
  · unfold mpathOf
    rw [mpath_last, St_final he hR]
  · intro y hy
    unfold mpathOf at hy
    obtain ⟨t, -, rfl⟩ := mem_mpath.mp hy
    exact St_proper hD he hR _ _
  · exact mpath_chain he hR
  · unfold mpathOf
    rw [mpath_length]
    unfold horizon
    have h1 : R.length ≤ Fintype.card V :=
      hR.len.trans (Finset.card_le_univ _)
    have h2 : 2 * R.length + 1 ≤ 2 * Fintype.card V + 1 := by omega
    have := Nat.mul_le_mul_right (Fintype.card V + 1) h2
    rw [← hRdef]
    omega

/-- A visit time of `y` on the marker path of `π` (`0` if `y` is not visited). -/
private noncomputable def large_time (L : V → Finset ℕ) (e : (V → ℕ) × (V → ℕ)) (π : List ℕ)
    (y : V → ℕ) : ℕ := by
  classical
  exact if h : ∃ t ≤ horizon (roundsOf L e π), stOf L e π t = y then Classical.choose h else 0

private theorem large_time_spec {e : (V → ℕ) × (V → ℕ)} {π : List ℕ} {y : V → ℕ}
    (h : y ∈ mpathOf L e π) :
    large_time L e π y ≤ horizon (roundsOf L e π) ∧ stOf L e π (large_time L e π y) = y := by
  have h' := mem_mpathOf.mp h
  unfold large_time
  rw [dif_pos h']
  exact Classical.choose_spec h'

/-- Weighted visits of large inversions to one state. -/
theorem large_visits (hD : IslandDense G L q) (hq : islandQ ≤ q) (y : V → ℕ) :
    ∑ e ∈ (Inv G L).filter Large, ∑ π ∈ plansOf G L q e,
        wtOf G L q e π * ((mpathOf L e π).count y : ℝ) ≤
      ((2 * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) + 1) *
        (100 * (q : ℝ) ^ 3 * ((Fintype.card V : ℝ) + 1) ^ 7) := by
  classical
  -- Repeated visits cost at most the route length.
  have hΛ : ∀ e ∈ (Inv G L).filter Large, ∀ π ∈ plansOf G L q e,
      wtOf G L q e π * ((mpathOf L e π).count y : ℝ) ≤
        ((2 * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) + 1) *
          (if y ∈ mpathOf L e π then wtOf G L q e π else 0) := by
    intro e he π hπ
    obtain ⟨heI, hl⟩ := Finset.mem_filter.mp he
    have hw : 0 ≤ wtOf G L q e π := Choice.wt_nonneg _ _ _ _
    split_ifs with hy
    · have hlen := (large_routes hD hq heI hl hπ).2
      have hc : (mpathOf L e π).count y ≤
          (2 * Fintype.card V + 1) * (Fintype.card V + 1) + 1 :=
        List.count_le_length.trans hlen
      have hc' : ((mpathOf L e π).count y : ℝ) ≤
          (2 * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) + 1 := by
        exact_mod_cast hc
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hc' hw
    · rw [List.count_eq_zero_of_not_mem hy]
      simp
  -- Charge each visiting pair to its recorded advice.
  have hkey : ∑ e ∈ (Inv G L).filter Large, ∑ π ∈ plansOf G L q e,
      (if y ∈ mpathOf L e π then wtOf G L q e π else 0) ≤ ∑ α ∈ advSet q y, bnd q α := by
    have hexp : ∀ e ∈ (Inv G L).filter Large, ∀ π ∈ plansOf G L q e,
        (if y ∈ mpathOf L e π then wtOf G L q e π else 0) =
          ∑ α ∈ advSet q y, (if y ∈ mpathOf L e π ∧ advOf L e π (large_time L e π y) = α
            then wtOf G L q e π else 0) := by
      intro e he π hπ
      obtain ⟨heI, hl⟩ := Finset.mem_filter.mp he
      by_cases hy : y ∈ mpathOf L e π
      · have ht := large_time_spec hy
        have hmem := advOf_mem hD hq heI hl hπ ht.1
        rw [ht.2] at hmem
        simp only [hy, true_and, if_true]
        rw [Finset.sum_ite_eq, if_pos hmem]
      · simp [hy]
    rw [Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun π hπ => hexp e he π hπ]
    rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_le_sum fun α _ => ?_
    by_cases hex : ∃ e ∈ (Inv G L).filter Large, ∃ π ∈ plansOf G L q e,
        y ∈ mpathOf L e π ∧ advOf L e π (large_time L e π y) = α
    · obtain ⟨e0, he0, π0, hπ0, hy0, hα0⟩ := hex
      obtain ⟨he0I, hl0⟩ := Finset.mem_filter.mp he0
      have ht0 := large_time_spec hy0
      rw [Finset.sum_eq_single_of_mem e0 he0 ?_]
      · calc _ ≤ ∑ π ∈ (plansOf G L q e0).filter (fun π =>
                π.take (prefOf L e0 π0 (large_time L e0 π0 y)).length =
                  prefOf L e0 π0 (large_time L e0 π0 y)), wtOf G L q e0 π := by
              rw [← Finset.sum_filter]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro π hπ
                rw [Finset.mem_filter] at hπ ⊢
                obtain ⟨hπP, hyπ, hαπ⟩ := hπ
                have htπ := large_time_spec hyπ
                have hdec := decode hD hq he0I he0I hl0 hl0 hπP hπ0 htπ.1 ht0.1
                  (htπ.2.trans ht0.2.symm) (hαπ.trans hα0.symm)
                refine ⟨hπP, ?_⟩
                have := take_prefOf hD hq he0I hl0 hπP (large_time L e0 π y)
                rw [hdec.2] at this
                exact this
              · intro π _ _
                exact Choice.wt_nonneg _ _ _ _
          _ ≤ wtOf G L q e0 (prefOf L e0 π0 (large_time L e0 π0 y)) := by
              unfold plansOf wtOf
              exact Choice.sum_wt_prefix _ _ _ _ _
          _ ≤ bnd q (advOf L e0 π0 (large_time L e0 π0 y)) :=
              wt_prefOf_le hD hq he0I hl0 hπ0 _
          _ = bnd q α := by rw [hα0]
      · intro e he hne
        apply Finset.sum_eq_zero
        intro π hπ
        rw [if_neg]
        rintro ⟨hyπ, hαπ⟩
        obtain ⟨heI, hl⟩ := Finset.mem_filter.mp he
        have htπ := large_time_spec hyπ
        exact hne (decode hD hq heI he0I hl hl0 hπ hπ0 htπ.1 ht0.1
          (htπ.2.trans ht0.2.symm) (hαπ.trans hα0.symm)).1
    · rw [Finset.sum_eq_zero]
      · exact bnd_nonneg q α
      intro e he
      apply Finset.sum_eq_zero
      intro π hπ
      rw [if_neg]
      rintro ⟨hyπ, hαπ⟩
      exact hex ⟨e, he, π, hπ, hyπ, hαπ⟩
  have hΛ0 : (0 : ℝ) ≤ (2 * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) + 1 := by
    positivity
  calc _ ≤ ∑ e ∈ (Inv G L).filter Large, ∑ π ∈ plansOf G L q e,
          ((2 * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) + 1) *
            (if y ∈ mpathOf L e π then wtOf G L q e π else 0) :=
        Finset.sum_le_sum fun e he => Finset.sum_le_sum fun π hπ => hΛ e he π hπ
    _ = ((2 * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) + 1) *
          ∑ e ∈ (Inv G L).filter Large, ∑ π ∈ plansOf G L q e,
            (if y ∈ mpathOf L e π then wtOf G L q e π else 0) := by
        simp only [Finset.mul_sum]
    _ ≤ ((2 * (Fintype.card V : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) + 1) *
          ∑ α ∈ advSet q y, bnd q α := mul_le_mul_of_nonneg_left hkey hΛ0
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_bnd_le hD y) hΛ0

end Endpoint.External
