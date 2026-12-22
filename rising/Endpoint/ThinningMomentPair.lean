import Endpoint.ThinningMomentPairDefs

/-! # Exact mass of eligible reports before the mask-size cutoff -/

open Finset
noncomputable section

namespace Endpoint.Thinning
open ReportLaw Reports Erasure

variable {V C : Type*} [DecidableEq V] (s : Finset V) (r : ℝ) (Q : Finset V)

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

/-- Once the two positive holders are fixed, summation over the eligible
negative tests leaves only the other holders in the integrand. -/
theorem pair_sum_negative {H P : Finset V} (hH : H ⊆ Q) (hp : P ⊆ H) (hk : P.card = 2) :
    ∑ N ∈ (Q \ H).powerset, pair s r Q P N (r/2) = pairIntegral r H.card := by
  unfold pair pairIntegral
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro p _
    have ht : ∑ N ∈ (Q \ H).powerset, prob (Q \ H) (p/r) N = 1 := by
      simpa [avg] using avg_const (Q \ H) (p/r) 1
    dsimp only
    rw [← mul_sum]
    congr 1
    calc
      _ = ∑ N ∈ (Q \ H).powerset,
          (1/r)^2 * (1 - p/r)^(H.card-2) * prob (Q \ H) (p/r) N := by
        exact sum_congr rfl fun N hN => sample_split s r Q hH hp (mem_powerset.mp hN) hk p
      _ = _ := by rw [← mul_sum, ht, mul_one]
  · intro N _
    exact ((by fun_prop : Continuous (fun p : ℝ => 2 * (1-p))).mul
      (sample_cont s r Q P N)).intervalIntegrable _ _

variable [Fintype V] [Fintype C] [DecidableEq C] (x : V → Option C) (realSlots R : Finset V)

private lemma support {c : C} {P N : Finset V}
    (h : uncappedMass s r x realSlots R (.inr (.inr (c,true,P,N))) ≠ 0) :
    P ∈ (holders R x c ∩ realSlots).powersetCard 2 ∧ N ∈ (R \ holders R x c).powerset := by
  simp only [uncappedMass,tests,uncapped] at h
  by_cases ht : ∀ v, (named c P N v).check (x v) = true
  case neg => simp [ht] at h
  simp only [ht, implies_true, if_true] at h
  by_cases hs : P.card = 2 ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N ∧ P ⊆ realSlots
  · rw [if_pos hs] at h
    obtain ⟨hk,hp,hn,hd,hr⟩ := hs
    have hq : P ∪ N ⊆ R := by
      intro j hj
      by_contra hno
      have him := mem_sdiff.mpr ⟨(union_subset hp hn hj),hno⟩
      have hm : ∏ k ∈ s \ R, (if k ∈ P ∪ N then (0 : ℝ) else 1) = 0 :=
        prod_eq_zero him (if_pos hj)
      apply h
      simp only [pair,sample,hm,mul_zero]
      simp
    refine ⟨mem_powersetCard.mpr ⟨subset_inter ?_ hr,hk⟩,mem_powerset.mpr ?_⟩
    · intro j hj
      exact mem_filter.mpr ⟨hq (mem_union_left _ hj),by simpa [named,hj,Test.check] using ht j⟩
    · intro j hj
      refine mem_sdiff.mpr ⟨hq (mem_union_right _ hj),fun h => ?_⟩
      have hne : x j ≠ some c := by
        simpa [named,hj,disjoint_left.mp hd.symm hj,Test.check] using ht j
      exact hne (mem_filter.mp h).2
  · exact (h (if_neg hs)).elim

private lemma eligible (hR : R ⊆ s) {c : C} {P N : Finset V}
    (hP : P ∈ (holders R x c ∩ realSlots).powersetCard 2)
    (hN : N ∈ (R \ holders R x c).powerset) :
    uncappedMass s r x realSlots R (.inr (.inr (c,true,P,N))) = pair s r R P N (r/2) := by
  obtain ⟨hp,hk⟩ := mem_powersetCard.mp hP
  have hn := mem_powerset.mp hN
  have ha : P ⊆ holders R x c := hp.trans inter_subset_left
  have hb : P ⊆ realSlots := hp.trans inter_subset_right
  have ha' : P ⊆ s := (ha.trans (filter_subset _ _)).trans hR
  have hb' : N ⊆ s := (hn.trans sdiff_subset).trans hR
  have hd : Disjoint P N := disjoint_left.mpr (fun _ i j => (mem_sdiff.mp (hn j)).2 (ha i))
  have ht : ∀ v, (named c P N v).check (x v) = true := by
    intro v
    by_cases hv : v ∈ P
    · simp [named,hv,Test.check,(mem_filter.mp (ha hv)).2]
    by_cases hv' : v ∈ N
    · have hm := mem_sdiff.mp (hn hv')
      have he : x v ≠ some c := fun e => hm.2 (mem_filter.mpr ⟨hm.1,e⟩)
      simp [named,hv,hv',Test.check,he]
    simp [named,hv,hv',Test.check]
  simp only [uncappedMass,tests,ht,uncapped,hk,ha',hb',hd,hb,and_self,if_true,
    implies_true]

private lemma color_sum (hR : R ⊆ s) (c : C) :
    (∑ P : Finset V, ∑ N : Finset V, uncappedMass s r x realSlots R (.inr (.inr (c,true,P,N)))) =
      (((holders R x c ∩ realSlots).card.choose 2) : ℝ) * pairIntegral r (holders R x c).card := by
  let H := holders R x c
  let A := (H ∩ realSlots).powersetCard 2
  let B := (R \ H).powerset
  let f (P N : Finset V) := uncappedMass s r x realSlots R (.inr (.inr (c,true,P,N)))
  calc
    _ = ∑ P ∈ A, ∑ N ∈ B, f P N := by
      have he : (∑ P, ∑ N, f P N) = ∑ P ∈ A, ∑ N, f P N := by
        symm
        refine sum_subset (subset_univ _) ?_
        intro P _ hP
        exact sum_eq_zero (fun N _ => by
          by_contra hz
          exact hP (support s r x realSlots R hz).1)
      refine he.trans (sum_congr rfl (fun P _ => ?_))
      symm
      refine sum_subset (subset_univ _) ?_
      intro N _ hN
      by_contra hz
      exact hN (support s r x realSlots R hz).2
    _ = ∑ _P ∈ A, pairIntegral r H.card := by
      refine sum_congr rfl (fun P hP => ?_)
      obtain ⟨hp,hk⟩ := mem_powersetCard.mp hP
      rw [← pair_sum_negative s r R (show H ⊆ R from filter_subset _ _)
        (hp.trans inter_subset_left) hk]
      exact sum_congr rfl (fun N hN => eligible s r x realSlots R hR hP hN)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; simp [A,H]

/-- The two positive slots must be real. All holders, including virtual
ones, constrain the negative tests. -/
theorem uncappedMass_sum (hR : R ⊆ s) :
    (∑ y, uncappedMass s r x realSlots R y) = ((Fintype.card C - s.card : ℕ) : ℝ) +
      ∑ c, (((holders R x c ∩ realSlots).card.choose 2) : ℝ) * pairIntegral r (holders R x c).card := by
  simp only [Index, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    Fintype.sum_bool, color_sum s r x realSlots R hR]
  simp [uncappedMass, uncapped, tests, Test.check]

end Endpoint.Thinning
