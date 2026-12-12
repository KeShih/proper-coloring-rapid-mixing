import Endpoint.Thinning

/-! # Integrating the mass of all reports with a fixed pair of holders -/

open Finset
open scoped Classical
noncomputable section
namespace Endpoint.Thinning

private lemma power_integral (k : ℕ) :
    (∫ p : ℝ in 0..1, (1-p)^k) = 1 / ((k : ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) 1, integral_pow]
  simp

variable {V : Type*} [DecidableEq V] (s Q : Finset V) (r : ℝ)

omit [DecidableEq V] in
private lemma sum_prob (F : Finset V) (p : ℝ) [DecidableEq V] :
    ∑ N ∈ F.powerset, prob F p N = 1 := by
  simpa [Thinning.avg] using avg_const F p 1

private lemma sample_split {H P N : Finset V} (hH : H ⊆ Q)
    (hp : P ⊆ H) (hn : N ⊆ Q \ H) (hcard : P.card = 2) (p : ℝ) :
    sample s r Q P N 1 p =
      (1 / r) ^ 2 * (1 - p / r) ^ (H.card - 2) * prob (Q \ H) (p / r) N := by
  have hout (i : V) (hi : i ∈ s \ Q) : i ∉ P ∪ N :=
    fun h => (mem_sdiff.mp hi).2 ((union_subset (hp.trans hH) (hn.trans (sdiff_subset))) h)
  unfold sample prob
  rw [prod_eq_one (s := s \ Q) (fun i h => if_neg (hout i h)), mul_one,
    ← prod_sdiff hH, mul_comm, ← prod_sdiff hp, ← prod_sdiff hn]
  rw [mul_comm (a := (∏ i ∈ H \ P, _)), mul_comm (a := (∏ i ∈ (Q \ H) \ N, _))]
  have h' : (H \ P).card = H.card - 2 := by rw [card_sdiff_of_subset hp,hcard]
  rw [← h', ← hcard]
  simp only [← prod_const]
  congr 1
  · congr 1
    · exact prod_congr rfl fun i hi => if_pos hi
    · refine prod_congr rfl fun i hi => ?_
      rw [if_neg (mem_sdiff.mp hi).2, if_neg (fun h => (mem_sdiff.mp (hn h)).2 (mem_sdiff.mp hi).1)]
  · congr 1
    · refine prod_congr rfl fun i hi => ?_
      rw [if_neg (fun h => (mem_sdiff.mp (hn hi)).2 (hp h)), if_pos hi]
    · refine prod_congr rfl fun i hi => ?_
      rw [if_neg (fun h => (mem_sdiff.mp (mem_sdiff.mp hi).1).2 (hp h)), if_neg (mem_sdiff.mp hi).2]

private lemma sample_cont (P N : Finset V) :
    Continuous (fun p => sample s r Q P N 1 p) := by
  unfold sample
  refine Continuous.mul (continuous_finsetProd Q ?_) continuous_const
  intro i _
  by_cases hp : i ∈ P
  · simp [hp]; exact continuous_const
  by_cases hn : i ∈ N <;> simp only [hp,hn,if_false,if_true] <;> fun_prop

private theorem one_pair {H P : Finset V} (hH : H ⊆ Q) (hP : P ⊆ H) (hp : P.card = 2)
    {b : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ r) :
    ∑ N ∈ (Q \ H).powerset, pair s r Q P N b ≤
      (2 / r ^ 2) * (1 / (((H.card - 2 : ℕ) : ℝ) + 1)) := by
  let k := H.card - 2
  let F := Q \ H
  let f (N : Finset V) (p : ℝ) := 2 * (1-p) * sample s r Q P N 1 p
  let g (p : ℝ) := 2 / r ^ 2 * (1-p)^k
  have hf (N : Finset V) : Continuous (f N) :=
    (by fun_prop : Continuous (fun p : ℝ => 2 * (1-p))).mul (sample_cont s Q r P N)
  have hg : Continuous g := by unfold g; fun_prop
  calc
    _ = ∫ p : ℝ in 0..b, ∑ N ∈ F.powerset, f N p := by
      rw [intervalIntegral.integral_finsetSum (fun N _ => (hf N).intervalIntegrable _ _)]
      rfl
    _ ≤ ∫ p : ℝ in 0..b, g p := by
      apply intervalIntegral.integral_mono_on hb
        ((continuous_finsetSum _ (fun N _ => hf N)).intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro p h
      have h₀ := h.1
      have h₁ : p ≤ r := h.2.trans hb'
      have hp1 : p / r ≤ 1 := (div_le_one hr).mpr h₁
      have hp2 : p ≤ p / r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right h₀ hr')
      have hpow : (1 - p/r)^k ≤ (1-p)^k :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp1) (sub_le_sub_left hp2 1) _
      calc
        _ = (2 / r^2 * ((1-p) * (1 - p/r)^k)) *
            ∑ N ∈ F.powerset, prob F (p/r) N := by
          rw [mul_sum]
          refine sum_congr rfl fun N hN => ?_
          unfold f
          rw [sample_split s Q r hH hP (mem_powerset.mp hN) hp]
          unfold k F
          ring
        _ ≤ _ := by
          rw [sum_prob,mul_one]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hpow) (by positivity)
          exact mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hp1) _) (by linarith)
    _ ≤ ∫ p : ℝ in 0..1, g p := by
      apply intervalIntegral.integral_mono_interval le_rfl hb (hb'.trans hr')
        _ (hg.intervalIntegrable _ _)
      filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioc (α := ℝ))] with p hp
      have hsub := sub_nonneg.mpr hp.2
      change 0 ≤ g p
      unfold g
      positivity
    _ = _ := by unfold g; rw [intervalIntegral.integral_const_mul,power_integral]

/-- At most a linear charge per color, even when the holder class is large. -/
theorem pair_group {H : Finset V} (hH : H ⊆ Q) {b : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ r) :
    ∑ P ∈ H.powersetCard 2, ∑ N ∈ (Q \ H).powerset, pair s r Q P N b ≤
      2 / r ^ 2 * (H.card : ℝ) := by
  refine (sum_le_sum (fun P hP => one_pair s Q r hH
    (mem_powersetCard.mp hP).1 (mem_powersetCard.mp hP).2 hr hr' hb hb')).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc,mul_one]
  apply (div_le_iff₀ (by positivity)).mpr
  have hm : (H.card : ℝ) ≤ ((H.card - 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show H.card ≤ H.card - 2 + 2 by omega)
  rw [Nat.cast_choose_two]
  nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) H.card)]

end Endpoint.Thinning
end
