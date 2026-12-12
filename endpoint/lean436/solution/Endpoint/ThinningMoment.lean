import Endpoint.ThinningMomentTruncate
import Endpoint.ThinningMomentLip

/-! # Sixteenth moment for the restricted report masks -/

open Finset

noncomputable section
namespace Endpoint.Thinning

open Reports ReportLaw Moments

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
  (s : Finset V) (r : ℝ) (x : V → Option C) (realSlots : Finset V)

def momentConstant : ℝ :=
  factor (4/r^2 + 4/r^3) 8 + (1/r)^16 * factor 1 8

theorem momentConstant_nonneg (hr : 0 < r) : 0 ≤ momentConstant r :=
  add_nonneg (factor_nonneg (by positivity) _)
    (mul_nonneg (by positivity) (factor_nonneg zero_le_one _))

theorem uncapped_avg_bounds (hr : 0 < r) (hr' : r ≤ 1) (hs : s.card ≤ Fintype.card C) :
    let m := avg s r (fun R => ∑ y, uncappedMass s r x realSlots R y)
    0 ≤ m ∧ m ≤ Fintype.card C := by
  dsimp only
  constructor
  · refine sum_nonneg fun R _ => mul_nonneg (prob_nonneg s r hr.le hr' R)
      (sum_nonneg fun y _ => ?_)
    rw [uncappedMass]
    split
    · exact uncapped_nonneg s r realSlots hr hr' R y
    exact le_rfl
  · refine le_trans ?_ (Nat.cast_le.mpr (card_le_univ (legal s x)))
    rw [← mass_sum s x hs, avg]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    by_cases h : ∀ v, (tests y v).check (x v) = true
    · simpa only [uncappedMass,mass,if_pos h,avg] using avg_uncapped_le s r realSlots hr hr' y
    simp [uncappedMass,mass,h]

lemma restricted_sum (R : Finset V) :
    (∑ y, restrictedMass s r x realSlots R y) =
      if R.card ≤ 2*r*Fintype.card C then ∑ y, uncappedMass s r x realSlots R y else 0 := by
  split <;> rename_i h <;> simp [restrictedMass,restrictedWeight,uncappedMass,h]

/-- Truncation is controlled by mask cardinality. The center remains the
original untruncated mean, common to all restricted masks. -/
theorem restricted_moment_eight (hr : 0 < r) (hr' : r ≤ 1) (hs : s.card ≤ Fintype.card C) :
    let m := avg s r (fun R => ∑ y, uncappedMass s r x realSlots R y)
    avg s r (fun R => |(∑ y, restrictedMass s r x realSlots R y) - m| ^ 16) ≤
      momentConstant r * (Fintype.card C : ℝ)^8 := by
  dsimp only
  simp_rw [restricted_sum]
  have hL : Lip s (fun R => ∑ y, uncappedMass s r x realSlots R y) (4/r^2 + 4/r^3) :=
    fun _ hR _ hi hni => uncappedMass_insert s r x realSlots hr hr' hR hi hni
  obtain ⟨hm0,hm⟩ := uncapped_avg_bounds s r x realSlots hr hr' hs
  by_cases hq : Fintype.card C = 0
  · have he : s = ∅ := card_eq_zero.mp (by omega)
    simp [he, hq, avg, prob]
  exact truncated hr hr' (by positivity) hL
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq : (1 : ℝ) ≤ Fintype.card C)
    (by exact_mod_cast hs) hm0 hm 8

theorem restricted_moment (hr : 0 < r) (hr' : r ≤ 1) (hs : s.card ≤ Fintype.card C) :
    let m := avg s r (fun R => ∑ y, uncappedMass s r x realSlots R y)
    avg s r (fun R => |(∑ y, restrictedMass s r x realSlots R y) - m| ^ 16) ≤
      momentConstant r * (Fintype.card C : ℝ)^12 := by
  refine (restricted_moment_eight s r x realSlots hr hr' hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (momentConstant_nonneg r hr)
  by_cases hq : Fintype.card C = 0
  · simp [hq]
  exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq) (by decide)

end Endpoint.Thinning
