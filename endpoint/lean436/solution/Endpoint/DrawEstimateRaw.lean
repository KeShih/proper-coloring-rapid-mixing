import Endpoint.DrawEstimateRawPair
import Endpoint.DrawEstimateRawNonpair
import Endpoint.HistoryCovMaskLocalSupport

/-! # Pointwise upper bounds for the raw mass of a mask -/

open Finset
open scoped Classical
noncomputable section

namespace Endpoint.Thinning

open ReportLaw Reports Erasure

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

private def pidx (c : C) (P N : Finset V) : Index V C := .inr (.inr (c,true,P,N))

private lemma pair_mass_bound (s Q : Finset V) (x : V → Option C) (m : Index V C → ℝ)
    (hQ : Q.card ≤ Fintype.card C) {r b : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ r)
    (hsupp : ∀ c P N, m (pidx c P N) ≠ 0 →
      (∀ v, (tests (pidx c P N) v).check (x v) = true) ∧
      (∀ v, v ∉ Q → tests (pidx c P N) v = .any) ∧
      P.card = 2 ∧ Disjoint P N ∧ m (pidx c P N) = pair s r Q P N b) :
    ∑ c : C, ∑ e : Finset V × Finset V, m (.inr (.inr (c,true,e))) ≤
      2 / r ^ 2 * Fintype.card C := by
  have hsum : ∑ c : C, ((holders Q x c).card : ℝ) ≤ Fintype.card C := by
    exact_mod_cast (show (∑ c : C, (holders Q x c).card) ≤ Fintype.card C by
      have := slot_count Q x
      omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2 / r ^ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  let H := holders Q x c
  let T := H.powersetCard 2 ×ˢ (Q \ H).powerset
  have ha : ∑ e : Finset V × Finset V, m (.inr (.inr (c,true,e))) =
      ∑ e ∈ T, m (.inr (.inr (c,true,e))) := by
    symm
    apply sum_subset (subset_univ _)
    rintro ⟨P,N⟩ _ hn
    by_contra h
    obtain ⟨ht,hv,hp,hd,_⟩ := hsupp c P N h
    apply hn
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,hp⟩,mem_powerset.mpr ?_⟩
    · intro i hi
      have hiQ : i ∈ Q := by
        by_contra hno
        simpa [pidx,tests,named,hi] using hv i hno
      exact mem_filter.mpr ⟨hiQ, by simpa [pidx,tests,named,hi,Test.check] using ht i⟩
    · intro i hi
      have hp' := disjoint_left.mp hd.symm hi
      have hiQ : i ∈ Q := by
        by_contra hno
        simpa [pidx,tests,named,hp',hi] using hv i hno
      have hne : x i ≠ some c := by
        simpa [pidx,tests,named,hp',hi,Test.check] using ht i
      exact mem_sdiff.mpr ⟨hiQ,fun h' => hne (mem_filter.mp h').2⟩
  rw [ha]
  unfold T
  rw [sum_product]
  refine le_trans ?_ (pair_group s Q r (show H ⊆ Q from filter_subset _ _) hr hr' hb hb')
  refine sum_le_sum fun P _ => sum_le_sum fun N _ => ?_
  change m (pidx c P N) ≤ _
  by_cases hm : m (pidx c P N) = 0
  · rw [hm]
    exact pair_nonneg s r hr Q P N hb hb' (hb'.trans hr')
  exact (hsupp c P N hm).2.2.2.2.le

omit [DecidableEq V] [DecidableEq C] in
private lemma split_reports (m : Index V C → ℝ) :
    ∑ y, m y = m (.inl ()) + (∑ j : V, m (.inr (.inl j))) +
      (∑ c : C, ∑ e : Finset V × Finset V, m (.inr (.inr (c,false,e)))) +
      (∑ c : C, ∑ e : Finset V × Finset V, m (.inr (.inr (c,true,e)))) := by
  simp only [Index,Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_prod_type,
    Fintype.sum_bool,sum_add_distrib]
  ring

theorem full_raw_bound (s Q : Finset V) (x : V → Option C)
    (hs : s.card ≤ Fintype.card C) (hQ : Q ⊆ s) :
    ∑ y, fullMass s (7/8) x Q y ≤ 12 * Fintype.card C := by
  have h := pair_mass_bound s Q x (fullMass s (7/8) x Q) ((card_le_card hQ).trans hs)
    (r := 7/8) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro c P N hn
      unfold fullMass at hn ⊢
      split_ifs at hn with ht
      · refine ⟨ht,fun _ hv => fullWeight_any hn hv,?_⟩
        rw [if_pos ht]
        simp only [pidx,fullWeight,if_true] at hn ⊢
        split_ifs at hn with hx
        · exact ⟨hx.1,hx.2.2.2,if_pos hx⟩
        contradiction
      contradiction)
  rw [split_reports]
  linarith only [full_nonpair s Q x hs,h,Nat.cast_nonneg (α := ℝ) (Fintype.card C)]

theorem restricted_raw_bound (s R : Finset V) (x : V → Option C) (realSlots : Finset V)
    {ρ : ℝ} (hs : s.card ≤ Fintype.card C) (hR : R ⊆ s) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∑ y, restrictedMass s ρ x realSlots R y ≤ (1 + 2 / ρ ^ 2) * Fintype.card C := by
  have h := pair_mass_bound s R x (restrictedMass s ρ x realSlots R)
    ((card_le_card hR).trans hs) hr hr' (b := ρ/2) (by positivity) (by linarith) (by
      intro c P N hn
      unfold restrictedMass at hn ⊢
      split_ifs at hn with ht
      · refine ⟨ht,fun _ hv => restrictedWeight_any hn hv,?_⟩
        rw [if_pos ht]
        simp only [pidx,restrictedWeight,uncapped] at hn ⊢
        split_ifs at hn with hc hx
        · exact ⟨hx.1,hx.2.2.2.1,by rw [if_pos hc,if_pos hx]⟩
        all_goals contradiction
      contradiction)
  rw [split_reports,add_mul,one_mul]
  refine add_le_add ?_ h
  have hm : restrictedMass s ρ x realSlots R (.inl ()) ≤ (Fintype.card C : ℝ) := by
    simp only [restrictedMass,restrictedWeight,uncapped]
    split_ifs
    · exact_mod_cast Nat.sub_le _ _
    all_goals exact Nat.cast_nonneg _
  simpa [restrictedMass,restrictedWeight,uncapped] using hm

end Endpoint.Thinning
end
