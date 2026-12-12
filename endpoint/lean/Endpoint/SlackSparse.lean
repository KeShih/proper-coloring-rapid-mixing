import Endpoint.SlackSparseInduction
import Endpoint.SlackObs

/-! # Polynomial mixing when the low-slack vertices induce a sparse graph -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Slack

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q D K : ℕ} {ε : ℝ} {Y : Finset W}

local notation "N" => ((Fintype.card W : ℝ) + 1)

/-- All sites in Y stay unobserved. At most D additional sites survive. -/
theorem sparse_terminal (hdeg : ∀ i, G.degree i + 2 ≤ q)
    (hY : ∀ i ∈ Y, (liveDeg G Y i : ℝ) ≤ K * Real.log N)
    (U : Finset W) (hdis : Disjoint Y U) (hu : U.card ≤ D)
    (σ : W → ℕ) (hσ : σ ∈ Ω G (unifList q)) (f : (W → ℕ) → ℝ) :
    finVar (pinned G (unifList q) (Y ∪ U) σ) f ≤
      ∑ i ∈ Y ∪ U, N ^ (5*D+K+4) *
        finNormSq (pinned G (unifList q) (Y ∪ U) σ) (Qv G (unifList q) i f) := by
  rcases Y.eq_empty_or_nonempty with he | hne
  · rw [he,empty_union]
    exact base hdeg U (show U.card ≤ 5*D+K+3 by omega) hσ f
  refine (sparse_physical hdeg hu Y hne hdis hσ f).trans ?_
  have hy : (Y.card : ℝ) ≤ N :=
    (Nat.cast_le.mpr (card_le_univ Y)).trans (le_add_of_nonneg_right zero_le_one)
  have hp : pot G Y ≤ N ^ (K+1) := by
    calc
      pot G Y ≤ ∑ _i ∈ Y, N ^ K := by
        refine sum_le_sum fun i hi => ?_
        apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
        rw [Real.log_pow, Real.log_pow]
        have htwo : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
        exact (mul_le_of_le_one_right (by positivity) htwo).trans (hY i hi)
      _ ≤ N ^ (K+1) := by
        rw [sum_const, nsmul_eq_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right hy (by positivity)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (finNormSq_nonneg _ _)
  rw [show 5*D+K+4 = 2*D+(K+1)+(3*D+3) by omega,
    pow_add N (2*D+(K+1)) (3*D+3), pow_add N (2*D) (K+1)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hy _) hp
      (sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)

theorem sparse_variance (hdeg : ∀ i, G.degree i + 2 ≤ q) (he : 0 < ε)
    (hslack : ∀ i ∉ Y, (1 + ε) * G.degree i ≤ q)
    (hY : ∀ i ∈ Y, (liveDeg G Y i : ℝ) ≤ K * Real.log N)
    (hD : 2 * (1 + ε) ≤ ε * D) (f : (W → ℕ) → ℝ) :
    finVar (Ω G (unifList q)) f ≤
      N ^ (6*D+K+4) * finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  have hL : ∀ i, G.degree i + 2 ≤ (unifList q i).card := by
    simpa only [unifList, card_range] using hdeg
  obtain ⟨σ,hσ⟩ := Ω_nonempty hL
  have hq : (0 : ℝ) < q := by
    obtain ⟨i⟩ := ‹Nonempty W›
    exact Nat.cast_pos.mpr ((show 0 < G.degree i + 2 by omega).trans_le (hdeg i))
  let c := ε / (1 + ε)
  have hc : 0 < c := by unfold c; positivity
  have hD' : 2 ≤ c * D := by
    unfold c
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr hD
  have hg : TruePin.Good G (unifList q) Yᶜ c := by
    apply TruePin.good_of_spare hq hc (fun _ _ => by simp [unifList])
    intro i hi
    simp only [TruePin.excess, unifList, card_range, c, div_mul_eq_mul_div]
    rw [div_le_iff₀ (by positivity)]
    linarith [hslack i (mem_compl.mp hi)]
  have hstart : 2 ≤ c * (D + 1 : ℝ) := by linarith
  refine (TruePin.polynomial_retention (double_energy.remaining.rootTreeBound G)
    (L := unifList q) (fun i => Or.inr (hL i)) ⟨σ,hσ⟩ hc hg f hstart hD').trans ?_
  have hfull : Ω G (unifList q) = pinned G (unifList q) (Y ∪ Yᶜ) σ := by simp [pinned]
  have hrun := run_obs (k := D) (B := N ^ (5*D+K+4)) (by positivity)
    (sparse_terminal hdeg hY) f (Yᶜ.card - min Yᶜ.card D) hσ hfull
    disjoint_compl_right (Nat.sub_le _ _) (by omega)
  rw [← hfull, union_compl, ← mul_sum, ← finInner_Lop_eq_sum_normSq] at hrun
  have hcH : (Yᶜ.card : ℝ) ≤ Fintype.card W := by exact_mod_cast card_le_univ Yᶜ
  rw [show 6*D+K+4 = D+(5*D+K+4) by omega,pow_add,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) D)
    hrun (TruePin.run_nonneg _ _ _) (by positivity)

theorem sparse_mixing (hdeg : ∀ i, G.degree i + 2 ≤ q) (he : 0 < ε)
    (hslack : ∀ i ∉ Y, (1 + ε) * G.degree i ≤ q)
    (hY : ∀ i ∈ Y, (liveDeg G Y i : ℝ) ≤ K * Real.log N)
    (hD : 2 * (1 + ε) ≤ ε * D) :
    guarantee G q (N ^ (6*D+K+7)) := by
  rcases le_or_gt q (2 * Fintype.card W) with hsmall | hlarge
  · obtain ⟨i⟩ := ‹Nonempty W›
    have hq : 0 < q := lt_of_lt_of_le (by omega) (hdeg i)
    apply guarantee_of_testBound (C := 6*D+K+4) hq hsmall
    apply gap_testBound
    intro f
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact sparse_variance hdeg he hslack hY hD f
  · apply (largePalette G q hlarge).mono (by positivity)
    exact pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by omega)

/-- A single exponent works for all graphs in this range. The number of
low-slack sites and the cut between the two sets are unrestricted. -/
theorem sparse_slack (K : ℕ) (he : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
        (F : SimpleGraph V) [DecidableRel F.Adj] (k : ℕ),
        (∀ i, F.degree i + 2 ≤ k) →
        (let Y := univ.filter (fun i => (k : ℝ) < (1+ε) * F.degree i)
         ∀ i ∈ Y, (liveDeg F Y i : ℝ) ≤ K * Real.log ((Fintype.card V : ℝ) + 1)) →
        guarantee F k (((Fintype.card V : ℝ) + 1) ^ C) := by
  obtain ⟨D,hD⟩ := exists_nat_ge (2 * (1 + ε) / ε)
  refine ⟨6*D+K+7, by omega, ?_⟩
  intro V _ _ _ F _ k hdeg hY
  refine sparse_mixing hdeg he ?_ hY ((div_le_iff₀' he).mp hD)
  intro i hi
  exact not_lt.mp (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))

end Endpoint.Slack
