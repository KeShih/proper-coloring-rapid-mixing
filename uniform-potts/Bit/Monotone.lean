import Bit.ResultWidth
/-! Monotonicity of the common resource bounds under padding. -/
namespace Bit
variable {N E D K n e d k : ℕ}
lemma tape_mono (h1 : n ≤ N) (h2 : e ≤ E) (h3 : d ≤ D) :
    tapeBound n e d ≤ tapeBound N E D := by
  have ha : activityBound n e ≤ activityBound N E := by unfold activityBound; gcongr
  have he : errorBound n e ≤ errorBound N E := by unfold errorBound; gcongr
  have hi : inverseBound n e ≤ inverseBound N E := by unfold inverseBound; gcongr
  have hs : sampleBound n e ≤ sampleBound N E := by unfold sampleBound; gcongr
  have ht : stepBound n e ≤ stepBound N E := by unfold stepBound; gcongr
  have hp : precisionBound n e ≤ precisionBound N E := by unfold precisionBound; gcongr
  have hw : ticketBound n e ≤ ticketBound N E := by unfold ticketBound pairBound; gcongr
  have hu : subBound n ≤ subBound N := by unfold subBound; gcongr
  have hb : batchBound n d ≤ batchBound N D := by unfold batchBound; gcongr
  unfold tapeBound unitBound
  gcongr

lemma result_mono (h1 : n ≤ N) (h2 : e ≤ E) (h3 : k ≤ K) :
    resultWidth n e k ≤ resultWidth N E K := by
  have ha : activityBound n e ≤ activityBound N E := by unfold activityBound; gcongr
  have he : errorBound n e ≤ errorBound N E := by unfold errorBound; gcongr
  have hi : inverseBound n e ≤ inverseBound N E := by unfold inverseBound; gcongr
  have hs : sampleBound n e ≤ sampleBound N E := by unfold sampleBound; gcongr
  have hp : parameterWidth n k ≤ parameterWidth N K := by unfold parameterWidth subBound; gcongr
  have hw : weightWidth n k ≤ weightWidth N K := by unfold weightWidth; gcongr
  have ht : estimateWidth n e k ≤ estimateWidth N E K := by unfold estimateWidth batchWidth; gcongr
  unfold resultWidth compWidth
  gcongr

lemma risk_mono {δ : ℚ} (r : ℕ) :
    Nat.clog 2 (invUp (δ / ((r:ℚ)+1))) ≤ r+1 + Nat.clog 2 (invUp δ) := by
  have hu : invUp (δ / ((r:ℚ)+1)) ≤ (r+1)*invUp δ := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [div_div_eq_mul_div,one_mul]
    simpa only [invUp,← mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left (Nat.le_ceil (1/δ)) (by positivity : (0:ℚ) ≤ r+1)
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact hu.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.le_pow_clog (by decide) _))
end Bit
