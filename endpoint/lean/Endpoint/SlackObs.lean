import Endpoint.SlackRun

/-! # Pinning with a fixed set of unobserved vertices -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Slack

universe u

variable {W : Type u} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}

/-- Each terminal fiber has live set Y ∪ U, where at most k candidates
remain in U. The fixed set Y need not satisfy a cardinality bound. -/
theorem run_obs {B : ℝ} (hB : 0 ≤ B) {k : ℕ} {Y : Finset W}
    (hbase : ∀ U : Finset W, Disjoint Y U → U.card ≤ k → ∀ σ ∈ Ω G (unifList q),
      ∀ f : (W → ℕ) → ℝ, finVar (pinned G (unifList q) (Y ∪ U) σ) f ≤
        ∑ i ∈ Y ∪ U, B * finNormSq (pinned G (unifList q) (Y ∪ U) σ) (Qv G (unifList q) i f))
    (f : (W → ℕ) → ℝ) (t : ℕ) {J : W → Finset ℕ} {H : Finset W} {σ : W → ℕ}
    (hσ : σ ∈ Ω G (unifList q)) (hJ : Ω G J = pinned G (unifList q) (Y ∪ H) σ)
    (hH : Disjoint Y H) (ht : t ≤ H.card) (hk : H.card ≤ t + k) :
    TruePin.run G f t J H ≤
      ∑ i ∈ Y ∪ H, B * finNormSq (pinned G (unifList q) (Y ∪ H) σ) (Qv G (unifList q) i f) := by
  induction t generalizing J H σ with
  | zero =>
    rw [TruePin.run, hJ]
    exact hbase H hH (by omega) σ hσ f
  | succ t ih =>
    let T := pinned G (unifList q) (Y ∪ H) σ
    let E (j : W) := Qv G (unifList q) j f
    have hne : H.Nonempty := card_pos.mp (by omega)
    rw [TruePin.run, hJ]
    refine le_trans (b := finE H fun _ => ∑ j ∈ Y ∪ H, B * finNormSq T (E j)) ?_
      (finE_const H hne _).le
    refine finE_mono H fun i hi => ?_
    have hY : i ∉ Y := fun hy => disjoint_left.mp hH hy hi
    have hu : (Y ∪ H).erase i = Y ∪ H.erase i := by
      ext j
      by_cases h : j = i
      · simp [h, hY]
      · simp [h]
    let F (j : W) (x : W → ℕ) :=
      finNormSq (pinned G (unifList q) ((Y ∪ H).erase i) x) (E j)
    calc
      _ ≤ finE T (fun x => ∑ j ∈ (Y ∪ H).erase i, B * F j x) := by
        apply finE_mono
        intro x hx
        have hxs : x ∈ pinned G (unifList q) (Y ∪ H) σ := hx
        have hchild : Ω G (TruePin.fixAt J i x) =
            pinned G (unifList q) (Y ∪ H.erase i) x := by
          rw [TruePin.fix_space (show x ∈ Ω G J from hJ.symm ▸ hxs), hJ,
            ← hu, pinned_erase hxs]
        have hc := card_erase_of_mem hi
        unfold F
        rw [hu]
        exact ih (mem_filter.mp hxs).1 hchild (hH.mono_right (erase_subset i H))
          (by omega) (by omega)
      _ = ∑ j ∈ (Y ∪ H).erase i, B * finNormSq T (E j) := by
        have hswap : finE T (fun x => ∑ j ∈ (Y ∪ H).erase i, B * F j x) =
            ∑ j ∈ (Y ∪ H).erase i, finE T (fun x => B * F j x) := by
          unfold finE
          rw [sum_comm, sum_div]
        rw [hswap]
        refine sum_congr rfl fun j _ => ?_
        rw [finE_smul]
        exact congrArg (B * ·) (pin_norm i (E j))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset i (Y ∪ H))
        fun _ _ _ => mul_nonneg hB (finNormSq_nonneg _ _)

end Endpoint.Slack
