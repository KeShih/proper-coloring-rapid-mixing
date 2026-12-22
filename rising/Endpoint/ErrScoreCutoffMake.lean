import Endpoint.ErrScoreCutoffMakeSlots

/-! # The exceptional cutoff for restricted reports -/

open Finset
open scoped Classical
noncomputable section

namespace Endpoint.Cutoff

open Reports ReportLaw Erasure

variable {V C : Type*} [DecidableEq V] [DecidableEq C] [Fintype C]
  (s : Finset V) (a b ρ : ℝ) (x : V → Option C) (y : Index V C)
  (ha : ρ < a) (hb : 8*ρ < b) (hq : 0 < Fintype.card C)

include ha hb hq in
theorem value_support (hp : 0 < value s a b ρ x y) :
    ((legal s x).card : ℝ) < 6*a*Fintype.card C ∨
    ∃ c, b*Fintype.card C/4 < ((holders s x c).card : ℝ) := by
  by_contra! hn
  have hl : 6*a*Fintype.card C ≤ ((legal s (masked x y)).card : ℝ) :=
    hn.1.trans (Nat.cast_le.mpr (card_le_card (masked_legal s x y)))
  have hm : (peak s (masked x y) : ℝ) ≤ b*Fintype.card C/4 := by
    obtain ⟨c, hc, he⟩ := Finset.exists_mem_eq_sup univ (univ_nonempty_iff.mpr
      (Fintype.card_pos_iff.mp hq)) (fun c => (holders s (masked x y) c).card)
    unfold peak
    rw [he]
    exact (Nat.cast_le.mpr (card_le_card (masked_holders s x y c))).trans (hn.2 c)
  rw [value,root_zero ha hb (Nat.cast_pos.mpr hq) hl hm,zero_pow (by decide : 2 ≠ 0)] at hp
  exact lt_irrefl _ hp

include ha hb hq in
theorem value_diff (x' : V → Option C) (k : ℝ) (hk : 0 ≤ k)
    (h : ((s.filter fun i => tests y i = .any ∧ x i ≠ x' i).card : ℝ) ≤ k)
    (hpass : ∀ i ∈ s, tests y i ≠ .any →
      (tests y i).check (x i) = true ∧ (tests y i).check (x' i) = true) :
    (value s a b ρ x' y - value s a b ρ x y)^2 ≤
      diffC a b ρ * (value s a b ρ x y + value s a b ρ x' y) * k^2 / (Fintype.card C : ℝ)^2 := by
  let E := s.filter fun i => tests y i = .any ∧ x i ≠ x' i
  have he : ∀ i ∈ s, tests y i = .any → i ∉ E → x i = x' i :=
    fun i hi ht hn => Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hi,ht,h⟩)
  obtain ⟨hL,hM⟩ := statistics_diff s x y x' hpass E he
  exact squared_diff ha hb (Nat.cast_pos.mpr hq) hk (hL.trans h) (hM.trans h)

variable [Fintype V]

/-- A positive ratio witnesses a sampled mask of size at most the truncation
threshold. Every tested position lies inside that mask. -/
lemma small_mask {r : Finset V} (ht : 0 < JointReport.ratio x r s ρ y) :
    ∃ E : Finset V, (E.card : ℝ) ≤ 2*ρ*Fintype.card C ∧
      ∀ i ∈ s, i ∉ E → x i = masked x y i := by
  have hu : Thinning.u s ρ x r y ≠ 0 := by
    intro hz
    rw [JointReport.ratio,hz,zero_div] at ht
    exact lt_irrefl _ ht
  obtain ⟨E,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hW : Thinning.restrictedWeight s ρ r E y ≠ 0 := by
    intro hzero
    exact he (by simp [Thinning.restrictedMass,hzero])
  refine ⟨E,?_,fun i _ hi => ?_⟩
  · by_contra hn
    exact hW (by simp [Thinning.restrictedWeight,hn])
  · simp [masked,Thinning.restrictedWeight_any hW hi]

include ha hb hq in
theorem value_one {r : Finset V} (ht : 0 < JointReport.ratio x r s ρ y)
    (h : ((legal s x).card : ℝ) ≤ 4*a*Fintype.card C ∨
      ∃ c, b*Fintype.card C/2 ≤ ((holders s x c).card : ℝ)) :
    value s a b ρ x y = 1 := by
  obtain ⟨E,hE,he⟩ := small_mask s ρ x y ht
  unfold value
  have hone : root a b ρ (Fintype.card C) (legal s (masked x y)).card
      (peak s (masked x y)) = 1 := by
    apply root_one ha hb (Nat.cast_pos.mpr hq)
    rcases h with h|⟨c,h⟩
    · left
      have hl : ((legal s (masked x y)).card : ℝ) ≤ (legal s x).card + (E.card : ℝ) := by
        exact_mod_cast legal_le s (masked x y) x E (fun i hi hv => (he i hi hv).symm)
      exact hl.trans (add_le_add h hE)
    · right
      have hm : ((holders s x c).card : ℝ) ≤ peak s (masked x y) + (E.card : ℝ) := by
        exact_mod_cast (holders_le s _ _ E he c).trans (Nat.add_le_add_right
          (holder_peak s (masked x y) c) _)
      linarith
  rw [hone, one_pow]

end Endpoint.Cutoff
end
