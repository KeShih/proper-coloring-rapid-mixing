import Endpoint.ScoreSlots

/-! # One-slot mass of masked pair reports -/

namespace Endpoint.ScoreSlots
open Finset ReportLaw Thinning
open scoped Classical
noncomputable section

private lemma power_integral (k : ℕ) :
    (∫ p : ℝ in 0..1, (1-p)^k) = 1 / ((k : ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ k) 1, integral_pow]
  simp

private lemma moment_integral (k : ℕ) :
    (∫ p : ℝ in 0..1, p * (1-p)^k) = 1 / (((k : ℝ)+1)*(k+2)) := by
  have h : (fun p : ℝ => p * (1-p)^k) = fun p : ℝ => (1-p)^k - (1-p)^(k+1) := by
    funext p
    rw [pow_succ]
    ring
  rw [h, intervalIntegral.integral_sub, power_integral, power_integral]
  · push_cast
    field_simp
    ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

variable {V : Type*} [DecidableEq V] (s Q : Finset V)

omit [DecidableEq V] in
private lemma sum_prob (F : Finset V) (p : ℝ) [DecidableEq V] :
    ∑ N ∈ F.powerset, prob F p N = 1 := by
  simpa [Thinning.avg] using avg_const F p 1

private lemma hit_prob (F : Finset V) (i : V) {p : ℝ} (hp : 0 ≤ p) :
    ∑ N ∈ F.powerset, (if i ∈ N then (1:ℝ) else 0) * prob F p N ≤ p := by
  by_cases hi : i ∈ F
  · have hh : (F.powerset.filter fun N => i ∈ N) =
        (F.erase i).powerset.image (insert i) := by
      ext N
      simp only [mem_filter,mem_powerset,mem_image]
      constructor
      · rintro ⟨hn,hm⟩
        exact ⟨N.erase i,erase_subset_erase i hn,insert_erase hm⟩
      · rintro ⟨M,hm,rfl⟩
        exact ⟨insert_subset hi (hm.trans (erase_subset _ _)),mem_insert_self ..⟩
    have inj : Set.InjOn (insert i) (↑(F.erase i).powerset : Set (Finset V)) := by
      intro N hn M hm he
      have h₁ : i ∉ N := fun hi => notMem_erase i F ((mem_powerset.mp hn) hi)
      have h₂ : i ∉ M := fun hi => notMem_erase i F ((mem_powerset.mp hm) hi)
      simpa [h₁,h₂] using congrArg (fun A : Finset V => A.erase i) he
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,hh,sum_image inj]
    refine le_of_eq ?_
    calc
      _ = ∑ N ∈ (F.erase i).powerset, p * prob (F.erase i) p N := by
        apply sum_congr rfl
        intro N hn
        have h₁ : i ∉ N := fun hi => notMem_erase i F ((mem_powerset.mp hn) hi)
        have h₂ : F \ insert i N = F.erase i \ N := by ext; simp; tauto
        rw [prob,prob,h₂,card_insert_of_notMem h₁,pow_succ]
        ring
      _ = _ := by rw [← mul_sum,sum_prob,mul_one]
  · have h (N : Finset V) (hn : N ∈ F.powerset) : i ∉ N :=
      fun h => hi (mem_powerset.mp hn h)
    rw [sum_eq_zero (fun N hn => by simp [h N hn])]
    exact hp

private lemma sample_split {H P N : Finset V} (hH : H ⊆ Q)
    (hp : P ⊆ H) (hn : N ⊆ Q \ H) (hcard : P.card = 2) (p : ℝ) :
    sample s (7/8) Q P N 1 p =
      (1 / (7/8)) ^ 2 * (1 - p / (7/8)) ^ (H.card - 2) * prob (Q \ H) (p / (7/8)) N := by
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
    Continuous (fun p => sample s (7/8) Q P N 1 p) := by
  unfold sample
  refine Continuous.mul (continuous_finsetProd Q ?_) continuous_const
  intro i _
  by_cases hp : i ∈ P
  · simp [hp]; exact continuous_const
  by_cases hn : i ∈ N <;> simp only [hp,hn,if_false,if_true] <;> fun_prop

private lemma fixed_pair {H P : Finset V} (hH : H ⊆ Q) (hP : P ⊆ H)
    (hp : P.card = 2) (i : V) :
    let k := H.card - 2
    let a := if i ∈ P then (1:ℝ) else 0
    ∑ N ∈ (Q \ H).powerset, (a + if i ∈ N then (1:ℝ) else 0) *
      pair s (7/8) Q P N (1/2) ≤
      4 * a * (1 / ((k:ℝ)+1)) + 8 * (1 / (((k:ℝ)+1)*(k+2))) := by
  intro k a
  have ha : 0 ≤ a := by unfold a; split <;> norm_num
  let b (N : Finset V) : ℝ := a + if i ∈ N then 1 else 0
  let f (N : Finset V) (p : ℝ) := b N * (2 * (1-p) * sample s (7/8) Q P N 1 p)
  let g (p : ℝ) := 4 * a * (1-p)^k + 8 * (p * (1-p)^k)
  have hf (N : Finset V) : Continuous (f N) :=
    continuous_const.mul ((by fun_prop : Continuous (fun p : ℝ => 2 * (1-p))).mul
      (sample_cont s Q P N))
  have hg : Continuous g := by unfold g; fun_prop
  let F := Q \ H
  calc
    _ = ∫ p : ℝ in 0..1/2, ∑ N ∈ F.powerset, f N p := by
      rw [intervalIntegral.integral_finsetSum (fun N _ => (hf N).intervalIntegrable _ _)]
      exact sum_congr rfl fun N _ => by unfold f; rw [intervalIntegral.integral_const_mul]; rfl
    _ ≤ ∫ p : ℝ in 0..1/2, g p := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_finsetSum _ (fun N _ => hf N)).intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro p h
      obtain ⟨h₀,h₁⟩ := h
      let r := p / (7/8)
      have hr : 0 ≤ r := by unfold r; positivity
      have hr' : r ≤ 1 := by unfold r; linarith
      let c := 2 * (1-p) * ((1 / (7/8)) ^ 2 * (1-r) ^ k)
      have hc : 0 ≤ c := by
        have ht := sub_nonneg.mpr hr'
        have h₁' : 0 ≤ 1-p := by linarith
        unfold c
        positivity
      have hb : ∑ N ∈ F.powerset, b N * prob F r N ≤ a + r := by
        simp only [b, add_mul, sum_add_distrib, ← mul_sum, sum_prob, mul_one]
        exact add_le_add le_rfl (hit_prob F i hr)
      calc
        _ = c * ∑ N ∈ F.powerset, b N * prob F r N := by
          rw [mul_sum]
          apply sum_congr rfl
          intro N hN
          unfold f
          rw [sample_split s Q hH hP (mem_powerset.mp hN) hp]
          unfold c k r F
          ring
        _ ≤ c * (a + r) := mul_le_mul_of_nonneg_left hb hc
        _ ≤ (4 * (1-p) ^ k) * (a + 2*p) := by
          have hpow : (1-r)^k ≤ (1-p)^k :=
            pow_le_pow_left₀ (by linarith) (by unfold r; linarith) _
          apply mul_le_mul _ (by unfold r; linarith) (by positivity) (by
            have : 0 ≤ 1-p := by linarith
            positivity)
          unfold c
          rw [← mul_assoc]
          exact mul_le_mul (by linarith) hpow (pow_nonneg (by linarith) _) (by norm_num)
        _ = _ := by unfold g; ring
    _ ≤ ∫ p : ℝ in 0..1, g p := by
      apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
        _ (hg.intervalIntegrable _ _)
      filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioc (α := ℝ))] with p hp
      have hpos := hp.1.le
      have hsub := sub_nonneg.mpr hp.2
      change 0 ≤ g p
      unfold g
      positivity
    _ = _ := by
      unfold g
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, power_integral, moment_integral]
      all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

private lemma incident_card (H : Finset V) (i : V) :
    ((H.powersetCard 2).filter fun P => i ∈ P).card ≤ H.card := by
  have h : (H.powersetCard 1).card = H.card := by simp
  rw [← h] -- use the singleton image for the cardinal bound
  refine card_le_card_of_injOn (fun P => P.erase i) ?_ ?_
  · intro P hP
    obtain ⟨hp,hi⟩ := mem_filter.mp hP
    obtain ⟨hs,hn⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by rw [card_erase_of_mem hi,hn]⟩
  · intro P hP R hR he
    simpa [insert_erase (mem_filter.mp hP).2,insert_erase (mem_filter.mp hR).2]
      using congrArg (insert i) he

private lemma pair_total {H : Finset V} (hH : H ⊆ Q) (i : V) :
    ∑ P ∈ H.powersetCard 2, ∑ N ∈ (Q \ H).powerset,
      ((if i ∈ P then (1:ℝ) else 0) + if i ∈ N then (1:ℝ) else 0) *
      pair s (7/8) Q P N (1/2) ≤ 24 := by
  let k := H.card - 2
  have hh : (H.card : ℝ) ≤ (k : ℝ) + 2 := by
    exact_mod_cast (show H.card ≤ k + 2 by unfold k; omega)
  have hc : (((H.powersetCard 2).filter fun P => i ∈ P).card : ℝ) ≤ (k : ℝ) + 2 :=
    le_trans (by exact_mod_cast incident_card H i) hh
  have hc' : ((H.powersetCard 2).card : ℝ) ≤ ((k : ℝ)+2)^2 := by
    rw [card_powersetCard]
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg H.card) hh 2)
    exact_mod_cast Nat.choose_le_pow H.card 2
  refine (sum_le_sum (fun P hP => fixed_pair s Q hH
    (mem_powersetCard.mp hP).1 (mem_powersetCard.mp hP).2 i)).trans ?_
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_boole,sum_const,nsmul_eq_mul]
  have ha : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk : (0 : ℝ) < k+1 := by positivity
  have hk' : (0 : ℝ) < k+2 := by positivity
  rw [show H.card - 2 = k from rfl]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc hk'.le]

variable {C : Type*} [DecidableEq C] [Fintype V] [Fintype C]
  (S : Finset V) (v : V → Option C) (x z : V → C) (i : V) (c : C)

open Erasure

def pairIndex (c : C) (P N : Finset V) : Index V C := .inr (.inr (c,true,P,N))

private lemma pair_data (P N : Finset V)
    (h : raw s Q S v x (pairIndex c P N) ≠ 0) :
    let H := Q.filter (fun i => readSlots v S x i = some c)
    P ∈ H.powersetCard 2 ∧ N ∈ (Q \ H).powerset ∧
    raw s Q S v x (pairIndex c P N) = pair s (7/8) Q P N (1/2) := by
  intro H
  simp only [raw,fullMass,pairIndex,tests,fullWeight,if_true] at h ⊢
  split_ifs at h with ht hs
  · obtain ⟨hok,hp,hn,hd⟩ := hs
    have hq : P ∪ N ⊆ Q := by
      intro j hj
      by_contra hno
      have him := mem_sdiff.mpr ⟨(union_subset hp hn hj),hno⟩
      have hm : ∏ k ∈ s \ Q, (if k ∈ P ∪ N then (0 : ℝ) else 1) = 0 := by
        apply prod_eq_zero him
        exact if_pos hj
      apply h
      simp only [pair,sample,hm,mul_zero]
      simp
    refine ⟨mem_powersetCard.mpr ⟨?_,hok⟩,mem_powerset.mpr ?_,by simp [ht,hok,hp,hn,hd]⟩
    · intro j hj
      exact mem_filter.mpr ⟨hq (mem_union_left _ hj),by simpa [named,hj,Test.check] using ht j⟩
    · intro j hj
      refine mem_sdiff.mpr ⟨hq (mem_union_right _ hj),fun h => ?_⟩
      have hne : readSlots v S x j ≠ some c := by
        simpa [named,hj,disjoint_left.mp hd.symm hj,Test.check] using ht j
      exact hne (mem_filter.mp h).2
  all_goals contradiction

theorem pair_bound : ∑ e, namedCharge s Q S v x z i c true e ≤ 72 := by
  let H := Q.filter (fun i => readSlots v S x i = some c)
  let U := H.powersetCard 2 ×ˢ (Q \ H).powerset
  let f := namedCharge s Q S v x z i c true
  have he : ∑ e, f e = ∑ e ∈ U, f e := by
    symm
    apply sum_subset (subset_univ _)
    rintro ⟨P,N⟩ _ h
    have hz : raw s Q S v x (pairIndex c P N) = 0 := by
      by_contra h'
      obtain ⟨hP,hN,_⟩ := pair_data s Q S v x c P N h'
      exact h (mem_product.mpr ⟨hP,hN⟩)
    change length (pairIndex c P N) * (price (pairIndex c P N) i x z *
      raw s Q S v x (pairIndex c P N)) = 0
    rw [hz,mul_zero,mul_zero]
  change ∑ e, f e ≤ 72
  rw [he]
  unfold U
  rw [sum_product]
  have h := mul_le_mul_of_nonneg_left (pair_total s Q (show H ⊆ Q from filter_subset _ _) i)
    (by norm_num : (0:ℝ) ≤ 3)
  norm_num only [show (3:ℝ) * 24 = 72 by norm_num] at h
  refine le_trans ?_ h
  rw [mul_sum]
  apply sum_le_sum
  intro P hP
  rw [mul_sum]
  apply sum_le_sum
  intro N hN
  change length (pairIndex c P N) * (price (pairIndex c P N) i x z *
    raw s Q S v x (pairIndex c P N)) ≤ _
  have hlen : length (pairIndex c P N) = 3 := by
    norm_num [length,positives,pairIndex,(mem_powersetCard.mp hP).2]
  rw [hlen]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hpair := pair_nonneg s (7/8) (by norm_num) Q P N
    (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  by_cases h0 : raw s Q S v x (pairIndex c P N) = 0
  · rw [h0,mul_zero]
    split_ifs <;> positivity
  rw [(pair_data s Q S v x c P N h0).2.2]
  apply mul_le_mul_of_nonneg_right _ hpair
  simp only [pairIndex,price]
  by_cases hp : i ∈ P <;> by_cases hn : i ∈ N <;>
    simp only [hp, hn, if_false, if_true, true_or, false_or, false_and, true_and] <;>
    split_ifs <;> norm_num

/-- A uniform weighted variation estimate for the masked full law. -/
theorem full_variation :
    ∑ y, length y * |raw s Q S v z y - raw s Q S v x y| ≤
      304 * (Pinning.changed S x z).card := by
  simpa only [show (2:ℝ) * (2 * (72 + 4)) = 304 by norm_num] using
    variation_of_pair s Q S v x z (B := 72) (by norm_num)
    (fun a b j _ c _ => pair_bound s Q S v a b j c)

end
end Endpoint.ScoreSlots
