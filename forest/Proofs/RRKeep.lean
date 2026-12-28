import Proofs.RREI
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Entropy kept by a random restriction. The mean over random sets of free sites is a
polynomial in the density p. Entropic independence bounds its logarithmic derivative. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR.EI

variable {n q : ℕ} {W : Weight n q}

/-- Mean of φ over random subsets of I of density p. -/
def thin (I : Finset (Fin n)) (φ : Finset (Fin n) → ℝ) (p : ℝ) : ℝ :=
  ∑ U ∈ I.powerset, p^U.card * (1-p)^(I.card - U.card) * φ U

theorem thin_one (I : Finset (Fin n)) (φ : Finset (Fin n) → ℝ) : thin I φ 1 = φ I := by
  unfold thin
  rw [sum_eq_single I]
  · simp
  · intro U hU hne
    have : U.card < I.card := card_lt_card (lt_of_le_of_ne (mem_powerset.mp hU) hne)
    rw [sub_self, zero_pow (by omega)]; ring
  · intro hc; exact absurd (mem_powerset_self I) hc

/-- Double counting of the pairs of a set and one of its points. -/
theorem sum_points (I : Finset (Fin n)) (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ U ∈ I.powerset, ∑ i ∈ U, F U i =
      ∑ U ∈ I.powerset, ∑ i ∈ I \ U, F (insert i U) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun s => ⟨s.1.erase s.2, s.2⟩) (fun s => ⟨insert s.2 s.1, s.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U, i⟩ hs
    simp only [mem_sigma, mem_powerset, mem_sdiff] at hs ⊢
    exact ⟨(erase_subset i U).trans hs.1, hs.1 hs.2, notMem_erase i U⟩
  · rintro ⟨U, i⟩ hs
    simp only [mem_sigma, mem_powerset, mem_sdiff] at hs ⊢
    exact ⟨insert_subset hs.2.1 hs.1, mem_insert_self i U⟩
  · rintro ⟨U, i⟩ hs
    simp only [mem_sigma] at hs
    simp only [insert_erase hs.2]
  · rintro ⟨U, i⟩ hs
    simp only [mem_sigma, mem_sdiff] at hs
    simp only [erase_insert hs.2.2]
  · rintro ⟨U, i⟩ hs
    simp only [mem_sigma] at hs
    simp only [insert_erase hs.2]

theorem thin_deriv (I : Finset (Fin n)) (φ : Finset (Fin n) → ℝ) {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (thin I φ) (p⁻¹ * ∑ U ∈ I.powerset, p^U.card * (1-p)^(I.card - U.card) *
      ∑ i ∈ U, (φ U - φ (U.erase i))) p := by
  have h1 : HasDerivAt (thin I φ) (∑ U ∈ I.powerset,
      ((U.card * p^(U.card-1)) * (1-p)^(I.card - U.card) +
        p^U.card * (((I.card - U.card : ℕ) : ℝ) * (1-p)^(I.card - U.card - 1) * (-1))) * φ U) p := by
    unfold thin
    refine HasDerivAt.fun_sum fun U _ => ?_
    refine HasDerivAt.mul_const (HasDerivAt.mul (hasDerivAt_pow U.card p) ?_) (φ U)
    exact HasDerivAt.fun_pow ((hasDerivAt_id p).const_sub 1) _
  convert h1 using 1
  have h2 := sum_points I fun U i => p^U.card * (1-p)^(I.card - U.card) * φ (U.erase i)
  have h3 : ∑ U ∈ I.powerset, p^U.card * (1-p)^(I.card - U.card) *
      ∑ i ∈ U, (φ U - φ (U.erase i)) =
      ∑ U ∈ I.powerset, (U.card * (p^U.card * (1-p)^(I.card - U.card)) * φ U -
        ((I.card - U.card : ℕ) : ℝ) * (p^(U.card+1) * (1-p)^(I.card - U.card - 1)) * φ U) := by
    rw [sum_sub_distrib]
    have e1 : ∀ U ∈ I.powerset, p^U.card * (1-p)^(I.card - U.card) *
        ∑ i ∈ U, (φ U - φ (U.erase i)) =
        U.card * (p^U.card * (1-p)^(I.card - U.card)) * φ U -
          ∑ i ∈ U, p^U.card * (1-p)^(I.card - U.card) * φ (U.erase i) := by
      intro U _
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, ← mul_sum]
      ring
    rw [sum_congr rfl e1, sum_sub_distrib, h2]
    congr 1
    refine sum_congr rfl fun U hU => ?_
    have e2 : ∀ i ∈ I \ U, p^(insert i U).card * (1-p)^(I.card - (insert i U).card) *
        φ ((insert i U).erase i) = p^(U.card+1) * (1-p)^(I.card - U.card - 1) * φ U := by
      intro i hi
      have hi' := (mem_sdiff.mp hi).2
      rw [card_insert_of_notMem hi', erase_insert hi', Nat.sub_sub]
    rw [sum_congr rfl e2, sum_const, nsmul_eq_mul, card_sdiff_of_subset (mem_powerset.mp hU)]
    ring
  rw [h3, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  have e3 : p⁻¹ * p^(U.card+1) = p^U.card := by
    rw [pow_succ]; field_simp
  have e4 : p⁻¹ * (U.card * p^U.card) = U.card * p^(U.card-1) := by
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · rw [h0]; simp
    · obtain ⟨m, hm⟩ : ∃ m, U.card = m+1 := ⟨U.card-1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ]; field_simp
  linear_combination ((1-p)^(I.card - U.card) * φ U) * e4 -
    (((I.card - U.card : ℕ) : ℝ) * (1-p)^(I.card - U.card - 1) * φ U) * e3

/-- A set function with small total discrete derivative keeps a power of the density. -/
theorem thin_keep (I : Finset (Fin n)) {φ : Finset (Fin n) → ℝ} {A : ℝ}
    (hφ : ∀ U, ∑ i ∈ U, (φ U - φ (U.erase i)) ≤ A * φ U) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    p ^ A * φ I ≤ thin I φ p := by
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt (fun s => s ^ (-A) * thin I φ s)
      (-A * s ^ (-A-1) * thin I φ s + s ^ (-A) * (s⁻¹ * ∑ U ∈ I.powerset,
        s^U.card * (1-s)^(I.card - U.card) * ∑ i ∈ U, (φ U - φ (U.erase i)))) s :=
    fun s hs => (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).mul (thin_deriv I φ hs.ne')
  have hanti : AntitoneOn (fun s : ℝ => s ^ (-A) * thin I φ s) (Set.Icc p 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc p 1)
      (fun s hs => (hd s (hp.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hd s (hp.trans hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs0 : 0 < s := hp.trans hs.1
      rw [(hd s hs0).deriv]
      have h1 : ∑ U ∈ I.powerset, s^U.card * (1-s)^(I.card - U.card) *
          ∑ i ∈ U, (φ U - φ (U.erase i)) ≤ A * thin I φ s := by
        unfold thin
        rw [mul_sum]
        refine sum_le_sum fun U _ => ?_
        have h2 : 0 ≤ s^U.card * (1-s)^(I.card - U.card) :=
          mul_nonneg (pow_nonneg hs0.le _) (pow_nonneg (by linarith [hs.2]) _)
        refine (mul_le_mul_of_nonneg_left (hφ U) h2).trans_eq ?_
        ring
      have h3 : 0 ≤ s ^ (-A) * s⁻¹ :=
        mul_nonneg (Real.rpow_nonneg hs0.le _) (inv_pos.mpr hs0).le
      have h4 := mul_le_mul_of_nonneg_left h1 h3
      rw [Real.rpow_sub_one hs0.ne', div_eq_mul_inv]
      linarith
  have h1 := hanti (Set.left_mem_Icc.mpr hp1) (Set.right_mem_Icc.mpr hp1) hp1
  simp only [Real.one_rpow, one_mul, thin_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hp.le A)
  rwa [← mul_assoc, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, one_mul] at h2

end Forest.RR.EI

namespace Forest.RR

open EI

/-- Entropy kept on average by a random set of free sites of density p. -/
theorem keep {n q : ℕ} {W : Weight n q} {J : Fin n → Fin n → ℝ} {T K b L : ℝ} (h : Local W J T K b L)
    (hT : 1 ≤ T) (hK : 1 ≤ K) (I : Finset (Fin n)) {f : Weight n q} (hf : ∀ x, 0 ≤ f x)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    p ^ (eiCost T K) * En W I f ≤
      ∑ U ∈ I.powerset, p^U.card * (1-p)^(I.card - U.card) * En W U f :=
  thin_keep I (φ := fun U => En W U f) (fun U => ei h hT hK U hf) hp hp1

end Forest.RR
